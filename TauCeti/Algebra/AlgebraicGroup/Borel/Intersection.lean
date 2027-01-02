/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Dual
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.InvariantForms
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Solvability
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.Points
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Regular
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Simple
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The Borel subgroups containing a torus

Let `G` be a reduced affine group of finite type over an algebraically closed field, and let `T` be
a torus in `G`, for example a maximal torus. The main theorem of this file is due to Chevalley: a
smooth connected unipotent closed subgroup that lies in every Borel subgroup containing `T` lies in
the unipotent radical of `G`. The characteristic is arbitrary.

Let `T` be maximal, let `I` be the intersection of the Borel subgroups containing `T`, and let `I°`
be its reduced identity component. In the classical form of the theorem the unipotent part of `I°`
is the unipotent radical `Rᵤ(G)`. The equivalence below describes `Rᵤ(G)` by the corresponding
universal property: it is the largest smooth connected unipotent closed subgroup of `I`.

## Main declarations

* `TauCeti.torusCommHopfAlgProperty.unipotentRadicalDefiningIdeal_le_iff`: a smooth connected
  unipotent closed subgroup of `G` lies in the unipotent radical of `G` if and only if it lies in
  every Borel subgroup containing `T`. Here `T` can be any torus, maximal or not.

## Implementation notes

The proof follows Luna, with simple representations in place of the flag variety. We may assume that
`T` is maximal, since a smaller torus lies in more Borel subgroups. By the criterion in
`Unipotent/Radical/Simple.lean` it suffices that the subgroup `U` acts trivially on each simple
representation `V`. A general cocharacter of `T` produces a vector `v` in `V` and a linear form `f`
on `V` with `f v ≠ 0`, both spanning `T`-stable lines with closed orbits. The stabilizer of such a
line contains a Borel subgroup containing `T`, so `U` fixes `v`, `f` and all translates of `f` under
the normalizer of `T`. By Borel's fixed point theorem for `T`, these translates have no common zero
on the orbit of the line through `v`. Hence they also have no common zero on the closure of a
`U`-orbit in it, and every such orbit is a point. For this last step Luna uses that orbits of
unipotent groups on affine varieties are closed. We use instead that a connected closed subset of a
projective space contained in an affine open subset is a point.

## References

* D. Luna, *Retour sur un théorème de Chevalley*, Enseign. Math. (2) 45 (1999), 317–320.
* P. Duarte, [TauCeti#73792](https://github.com/TauCetiProject/TauCeti/pull/73792), for the
  replacement of Luna's last step.
* C. Chevalley, *Séminaire sur la classification des groupes de Lie algébriques*, 1956–1958,
  Exposé 12, Théorème 1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.56 and §17.h.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]

attribute [local instance] Comodule.dual

/-- The points of `G` which lie in the closed subgroup defined by `I`. -/
local notation "pts" I => CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)

variable [Module.Finite k V] {T U : HopfIdeal k H}

/-- Let `T` preserve the lines through `v` and `g v`, and let `f v ≠ 0`. Then some translate of the
linear form `f` under the normalizer of `T` is not zero at `g v`. -/
private theorem exists_conjugate_eq_and_apply_ne_zero (hT : IsMaximalTorus k H.obj T) {v : V}
    (hvT : (k ∙ v).stabilizerHopfIdeal H ≤ T) {f : Module.Dual k V} (hfv : f v ≠ 0)
    {g : WithConv (H →ₐ[k] k)} (hgT : ((k ∙ v).stabilizerHopfIdeal H).conjugate g ≤ T) :
    ∃ n : WithConv (H →ₐ[k] k), T.conjugate n = T ∧
      Comodule.basePointsRepresentation (H := H) (Module.Dual k V) n f
        (Comodule.basePointsRepresentation V g v) ≠ 0 := by
  obtain ⟨n, hn, hng⟩ := hT.exists_mem_stabilizer_smul_mk_eq
    ((conjugate_one _).trans_le hvT) hgT
  rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate] at hn
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq] at hng
  -- The point `n⁻¹ g` preserves the line through `v`.
  have hline := (Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff (k ∙ v) _).mp hng
  rw [Submodule.map_span_singleton] at hline
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline ▸ Submodule.mem_span_singleton_self v)
  refine ⟨n, hn, fun h0 ↦ hfv ?_⟩
  rw [Comodule.basePointsRepresentation_dual_apply, ← mul_apply_eq_comp, ← map_mul] at h0
  rw [← hc, map_smul, h0, smul_zero]

/-- The translates of a linear form `f` under the normalizer of `T` have no common zero on a closed
orbit `G [v]`, where `T` preserves the line through `v` and `f v ≠ 0`. -/
private theorem exists_conjugate_eq_and_mem_basicOpen (hT : IsMaximalTorus k H.obj T) {v : V}
    (hv : Module.IsUnimodular k v)
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) v hv)))
    (hvT : (k ∙ v).stabilizerHopfIdeal H ≤ T) {f : Module.Dual k V} (hfv : f v ≠ 0)
    {x : Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k V))}
    (hx : x ∈ Set.range (Comodule.projectiveOrbitMap (H := H) v hv)) :
    ∃ n : WithConv (H →ₐ[k] k), T.conjugate n = T ∧
      x ∈ Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k V))
        (SymmetricAlgebra.ι k _
          (Comodule.basePointsRepresentation (H := H) (Module.Dual k V) n f)) := by
  by_contra! h
  -- The common zeros of the translates form a nonempty closed subset `Z` of the orbit.
  -- Its two conditions are read off below as the two components of a membership in `Z`.
  let Z := Set.range (Comodule.projectiveOrbitMap (H := H) v hv) ∩
    {y | ∀ n : WithConv (H →ₐ[k] k), T.conjugate n = T →
      y ∉ Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k V))
        (SymmetricAlgebra.ι k _
          (Comodule.basePointsRepresentation (H := H) (Module.Dual k V) n f))}
  have hZ : IsClosed Z := by
    refine hclosed.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ (Proj.basicOpen _ _).isOpen.isClosed_compl
  have hcand := torusCommHopfAlgProperty.isBorelCandidate hT.torus
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H T) :=
    isReduced_of_smoothCommHopfAlgProperty hcand.smooth
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H T)) :=
    hcand.geometricallyConnected.connectedSpace
  have : Group.IsSolvable (WithConv (FiniteTypeCommHopfAlgCat.quotient H T →ₐ[k] k)) :=
    hcand.geometricallySolvable.isSolvable
  -- It is preserved by `T`, so it contains a rational point `g [v]` which `T` fixes.
  obtain ⟨g, hgZ, hgT⟩ := exists_projectiveOrbitMap_kernelPoint_mem_and_conjugate_le
    ((k ∙ v).stabilizerHopfIdeal H) T v hv hZ ⟨x, hx, h⟩ Set.inter_subset_left
    (fun t ht y hy ↦ by
      refine ⟨?_, fun n hn hy' ↦ ?_⟩
      · rw [← Comodule.image_projectivePointTranslation_range_projectiveOrbitMap t v hv]
        exact Set.mem_image_of_mem _ hy.1
      · refine hy.2 (t⁻¹ * n) ?_ ?_
        · rw [conjugate_mul, hn]
          exact conjugate_eq_self_of_mem_quotientPointsSubgroup T (inv_mem ht)
        · rw [map_mul, mul_apply_eq_comp]
          exact (Comodule.projectivePointTranslation_preimage_basicOpen_ι t _).le hy')
    fun a ↦ (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff v hv a).mpr
  obtain ⟨n, hn, hne⟩ := exists_conjugate_eq_and_apply_ne_zero hT hvT hfv hgT
  exact hgZ.2 n hn ((Proj.mem_basicOpen _ _ _).mpr
    (mt (Comodule.ι_mem_projectiveOrbitMap_kernelPoint_iff ..).mp hne))

/-- Let `U` be a closed subgroup contained in every Borel subgroup containing `T`, where `T` is
smooth, connected and solvable. If `T` preserves a line whose orbit in the projective space is
closed, then the unipotent points of `U` fix this line pointwise. -/
private theorem basePointsRepresentation_eq_self_of_isClosed [IsReduced H]
    (hT : IsBorelCandidate k H T)
    (hU : ∀ B : HopfIdeal k H, IsBorelOverAlgClosed k H B → B ≤ T → B ≤ U) {v : V}
    (hv : Module.IsUnimodular k v)
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) v hv)))
    (hvT : (k ∙ v).stabilizerHopfIdeal H ≤ T) {u : WithConv (H →ₐ[k] k)} (hu : u ∈ pts U)
    (hunip : HopfAlgebra.IsUnipotentPoint u) :
    Comodule.basePointsRepresentation V u v = v := by
  -- The stabilizer contains a Borel subgroup of `G`, and therefore one containing `T`.
  have := Comodule.isProper_projectiveOrbitToSpec_of_isClosed V v hv hclosed
  obtain ⟨J, hJ, hvJ⟩ := exists_le_isBorelOverAlgClosed_of_isProper_projectiveOrbitToSpec _
    (Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints (H := H.obj) v hv)
  obtain ⟨B, hB, hvB, hBT⟩ := hJ.exists_isBorelOverAlgClosed_ge_le hvJ hT hvT
  -- So the unipotent point `u` preserves the line.
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H B) :=
    isReduced_of_smoothCommHopfAlgProperty ((isBorelOverAlgClosed_iff k H B).mp hB).2.prop.smooth
  exact hunip.basePointsRepresentation_eq_self_of_mem_span <|
    (Submodule.stabilizerHopfIdeal_span_singleton_le_vanishingIdeal_iff v (pts B)).mp
      (hvB.trans_eq (vanishingIdeal_quotientPointsSubgroup B).symm) u
      (CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ (hU B hB hBT) _ hu)

variable (V) in
/-- If `T` is a torus in `G`, then `G` has a cocharacter such that every rational point of `T` acts
by a scalar on each weight space of this cocharacter in `V`. -/
private theorem exists_cocharacter_forall_basePointsRepresentation_eq_smul
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T)) :
    ∃ l : H →ₐc[k] LaurentPolynomial k, ∀ n, ∀ t ∈ pts T, ∃ c : k,
      ∀ v ∈ l.cocharacterWeightSpace V n, Comodule.basePointsRepresentation V t v = c • v := by
  let q := (CommHopfAlgCat.mkQuotient H.obj T).hom
  obtain ⟨l, hl⟩ := (hT.split k _).exists_forall_exists_basePointsRepresentation_eq_smul q V
  refine ⟨l.comp q, fun n t ht ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (CommHopfAlgCat.range_mapDomain_mkQuotient H.obj T).superset ht
  exact (hl n).elim fun χ hχ ↦ ⟨_, hχ t⟩

omit [IsAlgClosed k] in
/-- Let `l` be a cocharacter of `G`, and let `g` be a rational point such that `g⁻¹` acts by a
scalar on each weight space of `l` in `V`. Then `g` maps every linear form on `V` of weight `-n` to
a multiple of itself. -/
private theorem basePointsRepresentation_dual_mem_span_singleton
    {l : H →ₐc[k] LaurentPolynomial k} {g : WithConv (H →ₐ[k] k)}
    (hg : ∀ i, ∃ c : k, ∀ x ∈ l.cocharacterWeightSpace V i,
      Comodule.basePointsRepresentation V g⁻¹ x = c • x)
    {n : ℤ} {f : Module.Dual k V} (hf : f ∈ l.cocharacterWeightSpace (Module.Dual k V) (-n)) :
    Comodule.basePointsRepresentation (H := H) (Module.Dual k V) g f ∈ k ∙ f := by
  -- The form `f` vanishes on all weight spaces other than `Vₙ`.
  obtain ⟨c, hc⟩ := hg n
  refine Submodule.mem_span_singleton.mpr ⟨c, Eq.symm ?_⟩
  refine Submodule.hom_ext_of_iSup_eq_top
    (l.iSup_cocharacterWeightSpace_eq_top V) fun i x hx ↦ ?_
  rw [LinearMap.smul_apply, Comodule.basePointsRepresentation_dual_apply]
  obtain rfl | hi := eq_or_ne i n
  · rw [hc x hx, map_smul]
  · obtain ⟨d, hd⟩ := hg i
    have hfx := l.mem_cocharacterWeightSpace_dual_iff.mp hf i (by rwa [neg_neg]) x hx
    simp only [hd x hx, map_smul, hfx, smul_zero]

variable (V) in
/-- In a simple representation `V` there are a vector `v` and a linear form `f` with `f v ≠ 0`,
both spanning lines which are preserved by the torus `T` and have closed orbits. -/
private theorem exists_apply_ne_zero_and_isClosed [IsReduced H]
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
    [IsSimpleOrder (Subcomodule k H V)] :
    ∃ (v : V) (hv : Module.IsUnimodular k v) (f : Module.Dual k V) (hf : Module.IsUnimodular k f),
      IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) v hv)) ∧
      (k ∙ v).stabilizerHopfIdeal H ≤ T ∧
      IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) f hf)) ∧
      (k ∙ f).stabilizerHopfIdeal H ≤ T ∧ f v ≠ 0 := by
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H T) :=
    isReduced_of_smoothCommHopfAlgProperty hT.smooth
  obtain ⟨l, hl⟩ := exists_cocharacter_forall_basePointsRepresentation_eq_smul V hT
  -- Let `n` be the largest weight of `l`.
  have := Comodule.nontrivial_of_isSimpleOrder k H V
  obtain ⟨n, hmax, hn⟩ : ∃ n, (∀ i > n, l.cocharacterWeightSpace V i = ⊥) ∧
      l.cocharacterWeightSpace V n ≠ ⊥ :=
    (InternalGrading.mk _ (l.isInternal_cocharacterWeightSpace V)).exists_top_piece
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hproj : l.cocharacterWeightProj V n ≠ 0 := fun h ↦ hw0 <| by
    rw [← l.cocharacterWeightProj_of_mem hw, h, LinearMap.zero_apply]
  -- Take `v` in `Vₙ` with closed orbit, and then `f` in the dual for the weight `n` of `-l`.
  obtain ⟨v, hv, hvn, -, hvc⟩ :=
    l.exists_mem_cocharacterWeightSpace_isClosed_range_projectiveOrbitMap hmax
      (l.cocharacterWeightProj_cocharacterWeightProj_self n)
      fun m hm ↦ Subcomodule.exists_apply_basePointsRepresentation_ne_zero hproj
        (Subcomodule.cyclic_eq_top_of_ne_zero hm)
  obtain ⟨f, hf, hfn, hfv, hfc⟩ :=
    l.oppositeCocharacter.exists_mem_cocharacterWeightSpace_isClosed_range_projectiveOrbitMap
      (M := Module.Dual k V) (φ := Module.Dual.eval k V v)
      (fun i hi ↦ by
        rw [BialgHom.cocharacterWeightSpace_oppositeCocharacter,
          BialgHom.cocharacterWeightSpace_dual_eq_bot_iff, neg_neg, hmax i hi])
      (fun φ ↦ by
        rw [Module.Dual.eval_apply, Module.Dual.eval_apply,
          BialgHom.cocharacterWeightProj_oppositeCocharacter,
          BialgHom.cocharacterWeightProj_dual_apply, neg_neg, l.cocharacterWeightProj_of_mem hvn])
      fun φ hφ ↦ by
        obtain ⟨g, hg⟩ :=
          Subcomodule.exists_apply_basePointsRepresentation_ne_zero (H := H) hφ
            (Subcomodule.cyclic_eq_top_of_ne_zero hv.ne_zero)
        refine ⟨g⁻¹, ?_⟩
        rwa [Module.Dual.eval_apply, Comodule.basePointsRepresentation_dual_apply, inv_inv]
  rw [BialgHom.cocharacterWeightSpace_oppositeCocharacter] at hfn
  -- The torus `T` is the closure of its rational points.
  rw [← vanishingIdeal_quotientPointsSubgroup T]
  refine ⟨v, hv, f, hf, hvc, ?_, hfc, ?_, hfv⟩
  · refine (Submodule.stabilizerHopfIdeal_span_singleton_le_vanishingIdeal_iff v _).mpr
      fun t ht ↦ ?_
    exact Submodule.mem_span_singleton.mpr ((hl n t ht).imp fun c hc ↦ (hc v hvn).symm)
  · exact (Submodule.stabilizerHopfIdeal_span_singleton_le_vanishingIdeal_iff f _).mpr
      fun t ht ↦ basePointsRepresentation_dual_mem_span_singleton (fun i ↦ hl i _ (inv_mem ht)) hfn

variable [IsReduced H]

/-- **Chevalley's theorem on the Borel subgroups containing a torus.** Let `T` be a torus in a
reduced affine group `G` of finite type over an algebraically closed field. A smooth connected
unipotent closed subgroup `U` of `G` lies in the unipotent radical of `G` if and only if it lies in
every Borel subgroup containing `T`. The inequalities are reversed because they compare defining
ideals.

In other words, the unipotent radical is the largest smooth connected unipotent closed subgroup of
the intersection of the Borel subgroups containing `T`. Chevalley's theorem is the case of a maximal
torus. The other cases follow, since a smaller torus lies in more Borel subgroups. -/
theorem _root_.TauCeti.torusCommHopfAlgProperty.unipotentRadicalDefiningIdeal_le_iff
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H U).obj)
    (hunip : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U)) :
    H.unipotentRadicalDefiningIdeal ≤ U ↔
      ∀ B : HopfIdeal k H, IsBorelOverAlgClosed k H B → B ≤ T → B ≤ U := by
  refine ⟨fun hU B hB _ ↦ hB.le_unipotentRadicalDefiningIdeal.trans hU, fun hU ↦ ?_⟩
  -- We may assume that `T` is a maximal torus.
  obtain ⟨S, hST, hS⟩ := exists_isMaximalTorus_le H hT
  replace hU (B : HopfIdeal k H) (hB : IsBorelOverAlgClosed k H B) (hBS : B ≤ S) : B ≤ U :=
    hU B hB (hBS.trans hST)
  let Q := FiniteTypeCommHopfAlgCat.quotient H U
  have : Algebra.Smooth k Q := ((smoothUnipotentCommHopfAlgProperty_iff k Q).mp hunip).1
  have : IsReduced Q := isReduced_of_smooth k Q
  have : ConnectedSpace (PrimeSpectrum Q) := hconn.connectedSpace
  refine (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le_iff_forall_isSimpleOrder
    H U hconn).mpr fun V _ _ _ _ _ u hu ↦ ?_
  obtain ⟨v, hv, f, hf, hvc, hvT, hfc, hfT, hfv⟩ := exists_apply_ne_zero_and_isClosed V hS.torus
  -- `U` fixes the translates of `f` under the normalizer of `S`.
  have hfix (n : WithConv (H →ₐ[k] k)) (hn : S.conjugate n = S) {u : WithConv (H →ₐ[k] k)}
      (hu : u ∈ pts U) :
      Comodule.basePointsRepresentation (Module.Dual k V) u
        (Comodule.basePointsRepresentation (H := H) (Module.Dual k V) n f) =
          Comodule.basePointsRepresentation (H := H) (Module.Dual k V) n f := by
    refine basePointsRepresentation_eq_self_of_isClosed
      (torusCommHopfAlgProperty.isBorelCandidate hS.torus) hU
      ((Comodule.isUnimodular_basePointsRepresentation_iff n f).mpr hf) ?_ ?_ hu
      (hunip.isUnipotentPoint_of_mem_quotientPointsSubgroup hu)
    · rwa [Comodule.range_projectiveOrbitMap_basePointsRepresentation]
    · rw [← Submodule.map_span_singleton,
        Submodule.stabilizerHopfIdeal_map_basePointsRepresentation, ← hn]
      exact conjugate_mono n hfT
  -- So it fixes every translate of `v`, and these span `V`.
  suffices h : Comodule.basePointsRepresentation V u = LinearMap.id from LinearMap.congr_fun h
  refine LinearMap.ext_on_range
    ((Subcomodule.cyclic_toSubmodule_eq_span (H := H) v).symm.trans <|
      Subcomodule.toSubmodule_eq_top.mpr (Subcomodule.cyclic_eq_top_of_ne_zero hv.ne_zero))
    fun g ↦ ?_
  open Comodule in
  refine
    basePointsRepresentation_eq_self_of_mem_quotientPointsSubgroup_of_forall_exists_mem_basicOpen
    U denseRange_kernelPoint (F := {φ | ∃ n, S.conjugate n = S ∧
      Comodule.basePointsRepresentation (H := H) (Module.Dual k V) n f = φ}) _
    ((Comodule.isUnimodular_basePointsRepresentation_iff g v).mpr hv) ?_ (fun x hx ↦ ?_) hu
  · rintro _ ⟨n, hn, rfl⟩ u hu
    rw [← inv_inv u, ← Comodule.basePointsRepresentation_dual_apply, hfix n hn (inv_mem hu)]
  · replace hx : x ∈ closure (Set.range (Comodule.projectiveOrbitMap (H := H) _
        ((Comodule.isUnimodular_basePointsRepresentation_iff g v).mpr hv))) :=
      closure_mono (Set.image_subset_iff.mpr fun _ _ ↦ Set.mem_range_self _) hx
    rw [Comodule.range_projectiveOrbitMap_basePointsRepresentation (hm := hv),
      hvc.closure_eq] at hx
    obtain ⟨n, hn, hxn⟩ := exists_conjugate_eq_and_mem_basicOpen hS hv hvc hvT hfv hx
    exact ⟨_, ⟨n, hn, rfl⟩, hxn⟩

end TauCeti.HopfIdeal
