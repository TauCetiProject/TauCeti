/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Topology.Algebra.GroupAction.SubMulAction
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Algebra.Group.Action.List
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Prod
import TauCeti.AlgebraicTopology.Cohomology.Cup.Even
import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberBundle
import TauCeti.AlgebraicTopology.Cohomology.TorusBorel.Homotopy
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.BettiNumber.Field
import TauCeti.Analysis.Fourier.Pontryagin.Torus
import TauCeti.LinearAlgebra.Dimension.SumInjective
import TauCeti.Topology.Algebra.GroupAction.CharacterAverage
import TauCeti.Topology.CWComplex.Classical.ComplexProjective
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Principal
import TauCeti.Topology.FiberBundle.Associated.FiberInclusion
import TauCeti.Topology.FiberBundle.Associated.TrivialAction
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import TauCeti.Topology.Instances.Shrink
import TauCeti.Topology.VectorBundle.Associated.Circle.Cover

/-!
# The Betti numbers of the fixed locus of a torus action

Let the torus `T = (S¹)^ι` act continuously on a compact Hausdorff space `M` whose homology over a
field `k` of characteristic zero is finite-dimensional, and suppose that an invariant open
neighbourhood `V` of the fixed locus is equivariantly homotopy equivalent to a space `A` with
trivial action, in the following sense: there are continuous equivariant maps `i : A → V` and
`r : V → A` with `r ∘ i = id`, and `i ∘ r` is joined to the identity of `V` by an equivariant
homotopy. An equivariant deformation retraction of `V` onto `A = M^T` is an example. This file
proves Borel's inequality

`∑ dim H_q(A; k) ≤ ∑ dim H_q(M; k)`

(`TauCeti.sum_bettiNumber_le_of_torus_homotopy`), in the stronger form in which both sums run over
the even degrees only, or over the odd degrees only
(`TauCeti.sum_bettiNumber_filter_modEq_le_of_torus_homotopy`). In particular the homology of `A` is
finite-dimensional (`TauCeti.finite_singularHomology_of_torus_homotopy`).

The inequality can be strict: the circle acts on itself without fixed points. It fails for finite
groups: the involution `[x : y : z : w] ↦ [x : y : -z : -w]` of `ℝP³` fixes two circles, with total
rational Betti number `4`, while that of `ℝP³` is `2`.

## The proof

* **Reduction to a circle.** Finitely many functions `Fⱼ : M → ℂ` of nontrivial weights `χⱼ` have
  no common zero outside `V`, and all `χⱼ` stay nontrivial after composition with some continuous
  homomorphism `S¹ → T` (`TauCeti.exists_continuousMonoidHom_forall_comp_ne_one`). The circle acts
  through this homomorphism without fixed points outside `V`, and `T` may be replaced by it.
* **The upper bound.** Let `Xₙ = S²ⁿ⁺¹ ×_{S¹} M → CPⁿ`. Since `CPⁿ` has one cell in each even
  dimension up to `2n`, `dim Hᵐ(Xₙ) ≤ ∑ dim H^q(M)`, over the `q ≤ m` with `q ≡ m` modulo `2`
  (`TauCeti.TopCat.finrank_singularCohomology_le_sum_of_mem_serreFibrations`).
* **The lower bound.** The product of the first Chern classes of the weights `χⱼ` is a nonzero
  multiple of `cᴸ`, for the generator `c` of `H²(CPⁿ; k)` and an `L` independent of `n`. By the
  localization argument, every multiple of `pr₂^* cᴸ` in `H*(A × CPⁿ)` is the restriction of a class
  of `Xₙ`. By the Künneth theorem these multiples contain, in degree `m = J + 2L ≤ 2n`, the direct
  sum of the spaces `H^q(A)` for `q ≤ J`, `q ≡ J` modulo `2`.

Comparing the two bounds and letting `J` grow gives the inequality.

This argument is carried out for spaces and fields in `Type`. The results hold in every universe for
a space `M` homeomorphic to one in `Type` (`Small.{0} M`), such as a compact manifold, since Betti
numbers over fields of characteristic zero are rational Betti numbers
(`TauCeti.bettiNumber_eq_bettiNumber_rat_of_homeomorph`).

## Main results

* `TauCeti.finite_singularHomology_of_torus_homotopy`: the homology of `A` is finite-dimensional.
* `TauCeti.sum_bettiNumber_filter_modEq_le_of_torus_homotopy`: the inequality in the degrees of a
  given parity.
* `TauCeti.sum_bettiNumber_le_of_torus_homotopy`: the inequality for the total Betti numbers.
* `TauCeti.sum_bettiNumber_le_of_isOpenEmbedding_of_torus_homotopy`: the same, for a space `Y`
  that embeds equivariantly as an open neighbourhood of the fixed locus.

## References

* A. Borel et al., *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, 1960,
  Chapter IV.
* W.-Y. Hsiang, *Cohomology Theory of Topological Transformation Groups*, Ergebnisse der Mathematik
  85, 1975, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
-/

public section

noncomputable section

universe u

open Bundle CategoryTheory CartesianMonoidalCategory ContinuousMap DirectSum Module MonoidalCategory
  TauCeti.AssociatedBundle Topology

open scoped TauCeti.ComplexProjectiveSpace

namespace TauCeti

open ComplexProjectiveSpace

variable {M : Type} [TopologicalSpace M] [MulAction Circle M] [ContinuousSMul Circle M]
  (k : Type) [Field k]

local notation "Hk[" n ", " X "]" => _root_.TopCat.singularCohomology (𝟙_ (ModuleCat k)) k
  (𝟙_ (ModuleCat k)) X n

local notation "Borel[" n ", " F "]" =>
  TopCat.of (TotalSpace F (AssociatedBundle Circle (MapFiber (ComplexProjectiveSpace.mk n)) F))

/-- The cohomology of `S²ⁿ⁺¹ ×_{S¹} M`, a bundle with fibre `M` over `CPⁿ`, which has one cell in
each even dimension up to `2n`. -/
private theorem finite_and_finrank_borel_le (n m : ℕ)
    (hM : ∀ q, Module.Finite k Hk[q, TopCat.of M]) :
    Module.Finite k Hk[m, Borel[n, M]] ∧ finrank k Hk[m, Borel[n, M]] ≤
      ∑ x ∈ Finset.antidiagonal m with Even x.1, finrank k Hk[x.2, TopCat.of M] := by
  let := cwComplex n
  have := finite_cwComplex (n := n)
  -- The coefficients `𝟙_ (ModuleCat k)` are `ModuleCat.of k k` by definition.
  refine ⟨TopCat.finite_singularCohomology_totalSpace k k (𝟙_ (ModuleCat.{0} k))
      (fun i _ ↦ RelCWComplex.FiniteType.finite_cell i)
      fun q _ ↦ have := hM q; inferInstance,
    (TopCat.finrank_singularCohomology_totalSpace_le_sum k k (𝟙_ (ModuleCat.{0} k))
      (fun i _ ↦ RelCWComplex.FiniteType.finite_cell i) fun q _ ↦ hM q).trans ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [nat_card_cell_cwComplex]
  split_ifs with h₁ h₂ h₂
  · exact (one_mul _).le
  · exact absurd h₁.1 h₂
  all_goals exact (zero_mul _).trans_le (Nat.zero_le _)

/-- In characteristic zero, the class of a nontrivial character of the circle is a nonzero multiple
of the class of the Hopf line. -/
private theorem exists_ne_zero_forall_characterFirstChernClass_eq [CharZero k]
    {χ : Circle →ₜ* Circle} (hχ : χ ≠ 1) :
    ∃ a : k, a ≠ 0 ∧ ∀ n,
      (TopCat.of (ComplexProjectiveSpace n)).singularCohomologyRingCoefficientMap
        (Int.castRingHom k) 2 ((TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
        (PrincipalBundle.characterFirstChernClass (MapFiber (ComplexProjectiveSpace.mk n)) χ)) =
      a • hopfLineClass k n := by
  obtain ⟨a, ha, -⟩ := χ.existsUnique_circle_eq_zpow
  have hχa : χ = ContinuousMonoidHom.id Circle ^ a :=
    ContinuousMonoidHom.ext fun z ↦ (ha z).trans (by simp)
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact hχ (hχa.trans (zpow_zero _))
  refine ⟨a, Int.cast_ne_zero.2 ha₀, fun n ↦ ?_⟩
  rw [hχa, PrincipalBundle.characterFirstChernClass_zpow, characterFirstChernClass_hopf_id,
    map_zsmul, map_zsmul, hopfLineClass_def, Int.cast_smul_eq_zsmul]

variable {A : Type} [TopologicalSpace A] [MulAction Circle A] [ContinuousSMul Circle A]

/-- The equivariant deformation retraction of `V` onto `A` identifies the cohomology of
`S²ⁿ⁺¹ ×_{S¹} V` with that of `A × CPⁿ`, over `CPⁿ`. -/
private theorem exists_hom_bijective_and_comp_projHom_eq_snd {V : Type} [TopologicalSpace V]
    [MulAction Circle V] [ContinuousSMul Circle V] (hA : ∀ (t : Circle) (v : A), t • v = v)
    (i : A →[Circle] V) (r : V →[Circle] A) (hi : Continuous i) (hr : Continuous r)
    (hri : ∀ v, r (i v) = v) (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
    (hH : ∀ (s : unitInterval) (t : Circle) (v : V), H (s, t • v) = t • H (s, v)) (n : ℕ) :
    ∃ β : TopCat.of A ⊗ TopCat.of (ComplexProjectiveSpace n) ⟶ Borel[n, V],
      Function.Bijective (TopCat.singularCohomologyAlgHom (k := k) β) ∧
      β ≫ projHom Circle (MapFiber (ComplexProjectiveSpace.mk n)) V =
        snd (TopCat.of A) (TopCat.of (ComplexProjectiveSpace n)) := by
  let P := MapFiber (ComplexProjectiveSpace.mk n)
  -- Swap the factors, then apply the Borel map `(x, v) ↦ [p, i v]` of the retraction, for a frame
  -- `p` over `x`.
  let s : TopCat.of A ⊗ TopCat.of (ComplexProjectiveSpace n) ⟶
      TopCat.of (ComplexProjectiveSpace n × A) :=
    TopCat.ofHom (Homeomorph.prodComm A (ComplexProjectiveSpace n)).toContinuousMap
  let γ : TopCat.of (ComplexProjectiveSpace n × A) ⟶ Borel[n, V] :=
    TopCat.ofHom ⟨totalSpaceMap i ∘ (prodHomeomorphOfTrivial P hA).symm,
      (continuous_totalSpaceMap i hi).comp (Homeomorph.continuous _)⟩
  refine ⟨s ≫ γ, TopCat.bijective_singularCohomologyAlgHom _ fun m ↦ ?_, TopCat.ext fun y ↦ ?_⟩
  · rw [TopCat.singularCohomologyMap_comp]
    exact IsIso.comp_isIso'
      (isIso_singularCohomologyMap_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm P k k _ hA i r
        hi hr hri H hH m)
      (ContinuousMap.HomotopyEquiv.isIso_singularCohomologyMap
        (Homeomorph.prodComm A (ComplexProjectiveSpace n)).toHomotopyEquiv (ModuleCat.of k k) k _ m)
  · -- Both maps lie over `CPⁿ`. In `TopCat`, `snd` is by definition the second projection.
    have hsnd : snd (TopCat.of A) (TopCat.of (ComplexProjectiveSpace n)) y = y.2 := rfl
    rw [hsnd, CategoryTheory.comp_apply, CategoryTheory.comp_apply]
    simp only [s, γ, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk, Function.comp_apply,
      totalSpaceMap_proj, proj_prodHomeomorphOfTrivial_symm]
    -- What remains is that `s` swaps the factors.
    exact Prod.fst_swap

open PrincipalBundle in
/-- **The cokernel half of localization for circle actions.** There are maps
`A × CPⁿ → S²ⁿ⁺¹ ×_{S¹} M` such that every multiple of `(pr₂^* c)ᴸ`, for the class `c` of the Hopf
line, is a pullback, with `L` independent of `n`. -/
private theorem exists_forall_exists_hom_forall_exists_eq_pow_mul [CharZero k] [CompactSpace M]
    [T2Space M] (V : SubMulAction Circle M) (hV : IsOpen (V : Set M))
    (hfix : ∀ v : M, (∀ t : Circle, t • v = v) → v ∈ V)
    (hA : ∀ (t : Circle) (v : A), t • v = v) (i : A →[Circle] V) (r : V →[Circle] A)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
    (hH : ∀ (s : unitInterval) (t : Circle) (v : V), H (s, t • v) = t • H (s, v)) :
    ∃ L : ℕ, ∀ n, ∃ γ : TopCat.of A ⊗ TopCat.of (ComplexProjectiveSpace n) ⟶ Borel[n, M],
      ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := k) γ y =
        TopCat.singularCohomologyAlgHom
          (snd (TopCat.of A) (TopCat.of (ComplexProjectiveSpace n)))
          (DirectSum.of (fun n ↦ (Hk[n, _] : Type)) 2 (hopfLineClass k n)) ^ L * z := by
  -- On the compact complement of `V`, finitely many functions of nonzero weights have no common
  -- zero.
  obtain ⟨s, χ, F, hχ, hFχ, hcover⟩ :=
    hV.isClosed_compl.isCompact.exists_finset_ne_one_smul_eq_mul_ne_zero (A := Circle)
      fun x hx ↦ by
        by_contra! h
        exact hx (hfix x h)
  have hl (v : M) (hv : v ∉ V) : ∃ x ∈ s.toList, F x v ≠ 0 := by
    obtain ⟨x, hx, hxv⟩ := hcover v hv
    exact ⟨x, Finset.mem_toList.2 hx, hxv⟩
  choose! a ha₀ ha using fun x hx ↦
    exists_ne_zero_forall_characterFirstChernClass_eq k (hχ x hx)
  refine ⟨s.card, fun n ↦ ?_⟩
  let P := MapFiber (ComplexProjectiveSpace.mk n)
  obtain ⟨β, hβ, hproj⟩ := exists_hom_bijective_and_comp_projHom_eq_snd k hA i r hi hr hri H hH n
  refine ⟨β ≫ TopCat.ofHom ⟨totalSpaceMap (P := P) V.subtype,
    continuous_totalSpaceMap _ continuous_subtypeVal⟩, fun z ↦ ?_⟩
  set c : ⨁ m, (Hk[m, TopCat.of (ComplexProjectiveSpace n)] : Type) :=
    DirectSum.of (fun m ↦ (Hk[m, TopCat.of (ComplexProjectiveSpace n)] : Type)) 2
      (hopfLineClass k n)
  -- The product of the weights is a nonzero multiple of a power of the class of the Hopf line.
  have hprod : (s.toList.map a).prod ≠ 0 := List.prod_ne_zero fun h ↦ by
    obtain ⟨x, hx, hx₀⟩ := List.mem_map.1 h
    exact ha₀ x (Finset.mem_toList.1 hx) hx₀
  have hc : ∀ x ∈ s.toList, ∀ U : SubMulAction Circle M,
      _root_.TopCat.singularCohomologyMap (projHom Circle P U) 2
        (PrincipalBundle.characterFirstChernClass P (χ x)) = 0 →
      TopCat.singularCohomologyAlgHom (projHom Circle P U) (a x • c) = 0 := fun x hx U h ↦ by
    rw [← DirectSum.of_smul, ← ha x (Finset.mem_toList.1 hx) n,
      TopCat.singularCohomologyAlgHom_of, ← TopCat.singularCohomologyRingCoefficientMap_naturality,
      ← TopCat.uliftIntegralCohomologyEquiv_naturality, h, map_zero, map_zero, map_zero]
  obtain ⟨w, hw⟩ := hβ.2 ((s.toList.map a).prod⁻¹ • z)
  obtain ⟨y, hy⟩ :=
    exists_singularCohomologyAlgHom_totalSpaceMap_eq_list_prod_mul_of_characterFirstChernClass P χ
      (F := fun x ↦ F x) (fun x _ ↦ (F x).continuous)
      (fun x hx ↦ hFχ x (Finset.mem_toList.1 hx)) V hV hl hc w
  -- Pulled back along `β`, the projection to `CPⁿ` becomes `pr₂`.
  have hβ (x : ⨁ m, (Hk[m, TopCat.of (ComplexProjectiveSpace n)] : Type)) :
      TopCat.singularCohomologyAlgHom β (TopCat.singularCohomologyAlgHom (projHom Circle P V) x) =
        TopCat.singularCohomologyAlgHom
          (snd (TopCat.of A) (TopCat.of (ComplexProjectiveSpace n))) x := by
    rw [← AlgHom.comp_apply, ← TopCat.singularCohomologyAlgHom_comp, hproj]
  -- The product of the weights is `(∏ a) • cᴸ`, and the scalar `∏ a` cancels against `w`.
  have hlist : (s.toList.map fun x ↦ a x • c).prod = (s.toList.map a).prod • c ^ s.card := by
    rw [List.prod_map_smul_eq_prod_map_smul_pow, Finset.length_toList]
  refine ⟨y, ?_⟩
  rw [TopCat.singularCohomologyAlgHom_comp, AlgHom.comp_apply, hy, map_mul, hw, hlist, hβ]
  simp only [map_smul, map_pow]
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hprod, one_smul]

/-- If the products of `(pr₂^* u)ᴸ` lie in the image of `γ^*`, so do the classes
`pr₁^* a ⌣ pr₂^* uᵈ` with `L ≤ d`. -/
private theorem singularCup_mem_range_of_forall_exists_eq_pow_mul {X Y W : TopCat.{0}}
    (γ : X ⊗ Y ⟶ W) {u : Hk[2, Y]} {L : ℕ}
    (hγ : ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := k) γ y =
      TopCat.singularCohomologyAlgHom (snd X Y)
        (DirectSum.of (fun n ↦ (Hk[n, Y] : Type)) 2 u) ^ L * z)
    {q d m : ℕ} (hq : q + 2 * d = m) (hd : L ≤ d) (a : Hk[q, X]) :
    (X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom q (2 * d) m hq
        (_root_.TopCat.singularCohomologyMap (fst X Y) q a)
        (_root_.TopCat.singularCohomologyMap (snd X Y) (2 * d)
          (TopCat.singularCohomologyPow u d (mul_comm _ _))) ∈
      LinearMap.range (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{0} k)) γ m).hom := by
  set c := TopCat.singularCohomologyAlgHom (snd X Y)
    (DirectSum.of (fun n ↦ (Hk[n, Y] : Type)) 2 u) with hc
  -- The class `u` has even degree `2 * 1`, so its pullback is central.
  have hcomm (z : ⨁ n, (Hk[n, X ⊗ Y] : Type)) : Commute c z := by
    have h := TopCat.commute_singularCohomologyAlgHom_evenSingularCohomologyInclusion (snd X Y)
      (DirectSum.of _ 1 u) z
    rwa [TopCat.evenSingularCohomologyInclusion_of] at h
  set b := TopCat.singularCohomologyAlgHom (fst X Y) (DirectSum.of (fun n ↦ (Hk[n, X] : Type)) q a)
    with hb
  obtain ⟨y, hy⟩ := hγ (c ^ (d - L) * b)
  -- Since `c` is central, `cᴸ * (c ^ (d - L) * b) = b * c ^ d`.
  have hmul : c ^ L * (c ^ (d - L) * b) = b * c ^ d := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hd, ((hcomm _).pow_left _).eq]
  -- The power `c ^ d` is the pullback of `uᵈ`, a class of degree `2 * d`.
  have hcd : c ^ d = DirectSum.of (fun n ↦ (Hk[n, X ⊗ Y] : Type)) (2 * d)
      (_root_.TopCat.singularCohomologyMap (snd X Y) (2 * d)
        (TopCat.singularCohomologyPow u d (mul_comm _ _))) := by
    rw [hc, ← map_pow, ← TopCat.of_singularCohomologyPow u d (mul_comm _ _),
      TopCat.singularCohomologyAlgHom_of]
  refine ⟨y m, ?_⟩
  refine (TopCat.singularCohomologyAlgHom_apply γ y m).symm.trans ?_
  rw [hy, hmul, hcd, hb, TopCat.singularCohomologyAlgHom_of, ← TopCat.of_singularCup (X ⊗ Y) hq,
    DirectSum.of_eq_same]

/-- The bound on the cohomology of `X` in distinct degrees `q i` given by a map `X × CPⁿ → W` whose
image on cohomology contains the multiples of a power of the class of the Hopf line. -/
private theorem finite_and_sum_finrank_le_of_forall_exists_eq_pow_mul
    {X W : TopCat.{0}} {n : ℕ} (γ : X ⊗ TopCat.of (ComplexProjectiveSpace n) ⟶ W) {L : ℕ}
    (hγ : ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := k) γ y =
      TopCat.singularCohomologyAlgHom (snd X (TopCat.of (ComplexProjectiveSpace n)))
        (DirectSum.of (fun n ↦ (Hk[n, _] : Type)) 2 (hopfLineClass k n)) ^ L * z)
    {ι : Type*} [Fintype ι] {d q : ι → ℕ} {m : ℕ} (hd : Function.Injective d)
    (hdn : ∀ i, d i ≤ n) (hdL : ∀ i, L ≤ d i) (hq : ∀ i, q i + 2 * d i = m)
    [Module.Finite k Hk[m, W]] :
    (∀ i, Module.Finite k Hk[q i, X]) ∧ ∑ i, finrank k Hk[q i, X] ≤ finrank k Hk[m, W] := by
  let Y := TopCat.of (ComplexProjectiveSpace n)
  let g (i : ι) : Hk[q i, X] →ₗ[k] Hk[m, X ⊗ Y] :=
    ((X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom (q i) (2 * d i) m (hq i)).flip
      (_root_.TopCat.singularCohomologyMap (snd X Y) (2 * d i)
        (TopCat.singularCohomologyPow (hopfLineClass k n) (d i) (mul_comm _ _))) ∘ₗ
      (_root_.TopCat.singularCohomologyMap (fst X Y) (q i)).hom
  exact finite_and_sum_finrank_le_of_injective g (_root_.TopCat.singularCohomologyMap γ m).hom
    (fun i a ↦ singularCup_mem_range_of_forall_exists_eq_pow_mul k γ hγ (hq i) (hdL i) a)
    (injective_sum_singularCup_fst_singularCohomologyPow X
      (span_hopfLineClass_eq_top k) hd hdn hq)

/-- The dimensions of the cohomology of `A` in the degrees `J, J - 2, …` are bounded by those of the
cohomology of `M` in the degrees `J + 2L, J + 2L - 2, …`, with `L` independent of `J`. -/
private theorem exists_forall_finite_and_sum_finrank_le [CharZero k] [CompactSpace M]
    [T2Space M] (V : SubMulAction Circle M) (hV : IsOpen (V : Set M))
    (hfix : ∀ v : M, (∀ t : Circle, t • v = v) → v ∈ V)
    (hA : ∀ (t : Circle) (v : A), t • v = v) (i : A →[Circle] V) (r : V →[Circle] A)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
    (hH : ∀ (s : unitInterval) (t : Circle) (v : V), H (s, t • v) = t • H (s, v))
    (hM : ∀ q, Module.Finite k Hk[q, TopCat.of M]) :
    ∃ L : ℕ, ∀ J, Module.Finite k Hk[J, TopCat.of A] ∧
      ∑ x ∈ Finset.antidiagonal J with Even x.1, finrank k Hk[x.2, TopCat.of A] ≤
        ∑ x ∈ Finset.antidiagonal (J + 2 * L) with Even x.1, finrank k Hk[x.2, TopCat.of M] := by
  obtain ⟨L, hL⟩ :=
    exists_forall_exists_hom_forall_exists_eq_pow_mul k V hV hfix hA i r hi hr hri H hH
  refine ⟨L, fun J ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hL (J + 2 * L)
  obtain ⟨hfin, hle⟩ := finite_and_finrank_borel_le k (J + 2 * L) (J + 2 * L) hM
  have hι (x : (Finset.antidiagonal J).filter fun x ↦ Even x.1) :
      x.val.1 + x.val.2 = J ∧ Even x.val.1 := by
    simpa only [Finset.mem_filter, Finset.mem_antidiagonal] using x.property
  obtain ⟨hfinA, hsum⟩ := finite_and_sum_finrank_le_of_forall_exists_eq_pow_mul k γ hγ
    (ι := (Finset.antidiagonal J).filter fun x ↦ Even x.1) (d := fun x ↦ L + x.val.1 / 2)
    (q := fun x ↦ x.val.2) (m := J + 2 * L)
    (fun x y h ↦ by
      obtain ⟨h₁, l, h₂⟩ := hι x
      obtain ⟨h₃, l', h₄⟩ := hι y
      dsimp only at h
      exact Subtype.ext (Prod.ext (by omega) (by omega)))
    (fun x ↦ by have := hι x; omega) (fun x ↦ Nat.le_add_right _ _)
    (fun x ↦ by obtain ⟨h₁, l, h₂⟩ := hι x; omega)
  refine ⟨hfinA ⟨(0, J), by simp⟩, (le_of_eq ?_).trans (hsum.trans hle)⟩
  exact (Finset.sum_coe_sort _ fun x : ℕ × ℕ ↦ finrank k Hk[x.2, TopCat.of A]).symm

/-- The circle case of `TauCeti.finite_singularHomology_of_torus_homotopy` and
`TauCeti.sum_bettiNumber_filter_modEq_le_of_torus_homotopy`. -/
private theorem finite_and_sum_bettiNumber_le_circle [CharZero k] [CompactSpace M]
    [T2Space M] (V : SubMulAction Circle M) (hV : IsOpen (V : Set M))
    (hfix : ∀ v : M, (∀ t : Circle, t • v = v) → v ∈ V)
    (hA : ∀ (t : Circle) (v : A), t • v = v) (i : A →[Circle] V) (r : V →[Circle] A)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
    (hH : ∀ (s : unitInterval) (t : Circle) (v : V), H (s, t • v) = t • H (s, v))
    (hM : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of M))) :
    (∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of A))) ∧
    ∀ (s D : Finset ℕ) (p : ℕ), (∀ q ∉ D, bettiNumber k M q = 0) →
      ∑ q ∈ s with q ≡ p [MOD 2], bettiNumber k A q ≤
        ∑ q ∈ D with q ≡ p [MOD 2], bettiNumber k M q := by
  obtain ⟨L, hL⟩ := exists_forall_finite_and_sum_finrank_le k V hV hfix hA i r hi hr hri H hH
    fun q ↦ (TopCat.finite_singularCohomology_iff _ q).2 (hM q)
  refine ⟨fun q ↦ (TopCat.finite_singularCohomology_iff _ q).1 (hL q).1, fun s D p hD ↦ ?_⟩
  -- The degrees of `s` of the parity of `p` are at most `J`, which has this parity.
  have hle := (hL (2 * s.sup id + p)).2
  -- The coefficients `𝟙_ (ModuleCat k)` of `Hk` are `ModuleCat.of k k` by definition.
  have hb (X : Type) [TopologicalSpace X] (q : ℕ) :
      finrank k Hk[q, TopCat.of X] = bettiNumber k X q :=
    finrank_singularCohomology_eq_bettiNumber X q
  simp only [hb, Finset.Nat.sum_antidiagonal_filter_even_eq_sum_range_filter_modEq] at hle
  refine (Finset.sum_le_sum_of_subset fun q hq ↦ ?_).trans (hle.trans
    (Finset.sum_le_sum_of_ne_zero fun q hq hq₀ ↦ ?_))
  · obtain ⟨hqs, hqp⟩ := Finset.mem_filter.1 hq
    have := Finset.le_sup (f := id) hqs
    rw [Finset.mem_filter, Finset.mem_range]
    simp only [Nat.ModEq, id_eq] at hqp this ⊢
    omega
  · refine Finset.mem_filter.2 ⟨by_contra fun h ↦ hq₀ (hD q h), ?_⟩
    have := (Finset.mem_filter.1 hq).2
    simp only [Nat.ModEq] at this ⊢
    omega

section Torus

variable {ι : Type*} [Finite ι] {M : Type} [TopologicalSpace M] [MulAction (ι → Circle) M]
  [ContinuousSMul (ι → Circle) M] {A : Type} [TopologicalSpace A] [MulAction (ι → Circle) A]
  [ContinuousSMul (ι → Circle) A] [CharZero k] [CompactSpace M] [T2Space M]
  {V : SubMulAction (ι → Circle) M} (hV : IsOpen (V : Set M))
  (hfix : SubMulAction.fixedPoints (ι → Circle) M ≤ V)
  (hA : ∀ (t : ι → Circle) (v : A), t • v = v) (i : A →[ι → Circle] V) (r : V →[ι → Circle] A)
  (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
  (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
  (hH : ∀ (s : unitInterval) (t : ι → Circle) (v : V), H (s, t • v) = t • H (s, v))
  (hM : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
    (ModuleCat.of k k)).obj (TopCat.of M)))

include hV hfix hA hri hH hM

private theorem finite_and_sum_bettiNumber_le :
    (∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of A))) ∧
    ∀ (s D : Finset ℕ) (p : ℕ), (∀ q ∉ D, bettiNumber k M q = 0) →
      ∑ q ∈ s with q ≡ p [MOD 2], bettiNumber k A q ≤
        ∑ q ∈ D with q ≡ p [MOD 2], bettiNumber k M q := by
  have := Fintype.ofFinite ι
  -- Finitely many functions of nontrivial weights have no common zero outside `V`.
  obtain ⟨s, χ, F, hχ, hFχ, hcover⟩ :=
    hV.isClosed_compl.isCompact.exists_finset_ne_one_smul_eq_mul_ne_zero (A := ι → Circle)
      fun x hx ↦ by
        by_contra! h
        exact hx (hfix (SubMulAction.mem_fixedPoints.2 h))
  -- Some circle in the torus has no fixed points outside `V` either.
  obtain ⟨ψ, hψ⟩ := exists_continuousMonoidHom_forall_comp_ne_one (fun x : s ↦ χ x)
    fun x ↦ hχ x x.property
  -- Let the circle act through `ψ`. By `MulAction.compHom_smul_def`, `t • v` is then
  -- definitionally `ψ t • v`, so the hypotheses on the torus action specialise to `ψ t` below.
  let _ : MulAction Circle M := MulAction.compHom M (ψ : Circle →* (ι → Circle))
  let _ : MulAction Circle A := MulAction.compHom A (ψ : Circle →* (ι → Circle))
  have : ContinuousSMul Circle M := MulAction.continuousSMul_compHom (map_continuous ψ)
  have : ContinuousSMul Circle A := MulAction.continuousSMul_compHom (map_continuous ψ)
  let V' : SubMulAction Circle M := ⟨V, fun t _ hx ↦ V.smul_mem (ψ t) hx⟩
  refine finite_and_sum_bettiNumber_le_circle k V' hV (fun v hv ↦ ?_) (fun t v ↦ hA (ψ t) v)
    ⟨i, fun t v ↦ map_smul i (ψ t) v⟩ ⟨r, fun t v ↦ map_smul r (ψ t) v⟩ hi hr hri H
    (fun s t v ↦ hH s (ψ t) v) hM
  by_contra hvV
  obtain ⟨x, hx, hxv⟩ := hcover v hvV
  refine hψ ⟨x, hx⟩ (ContinuousMonoidHom.ext fun t ↦ Circle.ext ?_)
  have h := hFχ x hx (ψ t) v
  have hv' : ψ t • v = v :=
    (MulAction.compHom_smul_def (ψ : Circle →* (ι → Circle)) t v).symm.trans (hv t)
  rw [hv'] at h
  exact (mul_right_cancel₀ hxv ((one_mul _).trans h)).symm

end Torus

section Universe

variable {ι : Type*} [Finite ι] {M : Type u} [TopologicalSpace M] [MulAction (ι → Circle) M]
  [ContinuousSMul (ι → Circle) M] {A : Type u} [TopologicalSpace A] [MulAction (ι → Circle) A]
  [ContinuousSMul (ι → Circle) A] (k : Type u) [Field k] [CharZero k] [CompactSpace M] [T2Space M]
  [Small.{0} M]

section Embedding

variable {Y : Type u} [TopologicalSpace Y] [MulAction (ι → Circle) Y] (j : Y →[ι → Circle] M)
  (hj : IsOpenEmbedding j) (hfix : ∀ x : M, (∀ t : ι → Circle, t • x = x) → x ∈ Set.range j)
  (hA : ∀ (t : ι → Circle) (v : A), t • v = v) (i : A →[ι → Circle] Y) (r : Y →[ι → Circle] A)
  (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
  (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id Y))
  (hH : ∀ (s : unitInterval) (t : ι → Circle) (v : Y), H (s, t • v) = t • H (s, v))
  (hM : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
    (ModuleCat.of k k)).obj (TopCat.of M)))

include hj hfix hA hri hH hM

/-- The finiteness and the inequalities in every universe, for an equivariant open embedding
`j : Y → M` whose range contains the fixed locus: `M`, and so `A`, is homeomorphic to a space in
`Type`, in which the range of `j` is an invariant open subspace homeomorphic to `Y`, and the field
`k` can be replaced by `ℚ`. -/
private theorem finite_and_sum_bettiNumber_le_of_isOpenEmbedding :
    (∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of A))) ∧
    ∀ (s D : Finset ℕ) (p : ℕ), (∀ q ∉ D, bettiNumber k M q = 0) →
      ∑ q ∈ s with q ≡ p [MOD 2], bettiNumber k A q ≤
        ∑ q ∈ D with q ≡ p [MOD 2], bettiNumber k M q := by
  have : Small.{0} A := small_of_injective (hj.injective.comp (Function.LeftInverse.injective hri))
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let a : Shrink.{0} A ≃ₜ A := (Shrink.homeomorph A).symm
  -- `Shrink.homeomorph` is defined as `equivShrink` with its continuity, so these maps are
  -- equivariant because `equivShrink` is.
  have he (t : ι → Circle) (x : Shrink.{0} M) : e (t • x) = t • e x := equivShrink_symm_smul t x
  have ha (t : ι → Circle) (x : Shrink.{0} A) : a (t • x) = t • a x := equivShrink_symm_smul t x
  have : ContinuousSMul (ι → Circle) (Shrink.{0} M) :=
    e.isInducing.continuousSMul continuous_id fun {t x} ↦ he t x
  have : ContinuousSMul (ι → Circle) (Shrink.{0} A) :=
    a.isInducing.continuousSMul continuous_id fun {t x} ↦ ha t x
  -- Transport `Y` to the invariant open subspace `W = e⁻¹(range j)` and the retraction with it.
  let W : SubMulAction (ι → Circle) (Shrink.{0} M) :=
    ⟨e ⁻¹' Set.range j, fun t x ⟨y, hy⟩ ↦ ⟨t • y, by rw [map_smul, hy, he]⟩⟩
  let ψ : W ≃ₜ Y := (e.subtype fun _ ↦ Iff.rfl).trans hj.isEmbedding.toHomeomorph.symm
  have hjψ (w : W) : j (ψ w) = e w :=
    congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply ⟨e w, w.property⟩)
  have hψ (t : ι → Circle) (w : W) : ψ (t • w) = t • ψ w :=
    hj.injective (by rw [hjψ, map_smul, hjψ]; exact he t w)
  have hψ' (t : ι → Circle) (y : Y) : ψ.symm (t • y) = t • ψ.symm y := by
    rw [ψ.symm_apply_eq, hψ, ψ.apply_symm_apply]
  have h := finite_and_sum_bettiNumber_le ℚ (V := W) (hj.isOpen_range.preimage e.continuous)
    (fun x hx ↦ hfix (e x) fun t ↦ by rw [← he, SubMulAction.mem_fixedPoints.1 hx t])
    (A := Shrink.{0} A) (fun t x ↦ a.injective (by rw [ha, hA]))
    ⟨fun x ↦ ψ.symm (i (a x)), fun t x ↦ by rw [ha, map_smul, hψ']; rfl⟩
    ⟨fun w ↦ a.symm (r (ψ w)), fun t w ↦ by
      rw [hψ, map_smul, a.symm_apply_eq, id, ha, a.apply_symm_apply]⟩
    (ψ.symm.continuous.comp (hi.comp a.continuous))
    (a.symm.continuous.comp (hr.comp ψ.continuous))
    (fun x ↦ a.symm_apply_eq.2 ((congrArg r (ψ.apply_symm_apply _)).trans (hri _)))
    { toFun := fun x ↦ ψ.symm (H (x.1, ψ x.2))
      map_zero_left := fun w ↦ by
        rw [H.apply_zero]
        exact congrArg (fun x ↦ ψ.symm (i x)) (a.apply_symm_apply (r (ψ w))).symm
      map_one_left := fun w ↦ by
        rw [H.apply_one]
        exact ψ.symm_apply_apply w }
    (fun s t w ↦ (congrArg ψ.symm ((congrArg (fun v ↦ H (s, v)) (hψ t w)).trans
      (hH s t (ψ w)))).trans (hψ' t _))
    fun q ↦ (finite_singularHomology_iff_rat_of_homeomorph k e q).1 (hM q)
  simpa only [bettiNumber_eq_bettiNumber_rat_of_homeomorph k e,
    bettiNumber_eq_bettiNumber_rat_of_homeomorph k a,
    finite_singularHomology_iff_rat_of_homeomorph k a] using h

/-- **Borel's inequality for an equivariant open embedding.** Let the torus `T = (S¹)^ι` act
continuously on a compact Hausdorff space `M`, homeomorphic to a space in `Type`, with
finite-dimensional homology over a field `k` of characteristic zero. Let `j : Y → M` be an
equivariant open embedding whose range contains the fixed locus, and let `A` be a space with trivial
action, with continuous equivariant maps `i : A → Y` and `r : Y → A` such that `r ∘ i = id` and
`i ∘ r` is equivariantly homotopic to the identity of `Y`. If the Betti numbers of `M` vanish
outside the finite set `D`, then the sum of finitely many Betti numbers of `A` is at most the sum of
the Betti numbers of `M` in the degrees of `D`. -/
theorem sum_bettiNumber_le_of_isOpenEmbedding_of_torus_homotopy {D : Finset ℕ}
    (hD : ∀ q ∉ D, bettiNumber k M q = 0) (s : Finset ℕ) :
    ∑ q ∈ s, bettiNumber k A q ≤ ∑ q ∈ D, bettiNumber k M q := by
  have h (p : ℕ) := (finite_and_sum_bettiNumber_le_of_isOpenEmbedding k j hj hfix hA i r hi hr hri
    H hH hM).2 s D p hD
  have hodd (q : ℕ) : q ≡ 1 [MOD 2] ↔ ¬q ≡ 0 [MOD 2] := by
    simp only [Nat.ModEq]
    omega
  have h₁ := h 1
  simp only [hodd] at h₁
  rw [← Finset.sum_filter_add_sum_filter_not s (· ≡ 0 [MOD 2]),
    ← Finset.sum_filter_add_sum_filter_not D (· ≡ 0 [MOD 2])]
  exact add_le_add (h 0) h₁

end Embedding

variable {V : SubMulAction (ι → Circle) M} (hV : IsOpen (V : Set M))
  (hfix : SubMulAction.fixedPoints (ι → Circle) M ≤ V)
  (hA : ∀ (t : ι → Circle) (v : A), t • v = v) (i : A →[ι → Circle] V) (r : V →[ι → Circle] A)
  (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
  (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
  (hH : ∀ (s : unitInterval) (t : ι → Circle) (v : V), H (s, t • v) = t • H (s, v))
  (hM : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
    (ModuleCat.of k k)).obj (TopCat.of M)))

include hV hfix hA hri hH hM

/-- **The homology of the fixed locus of a torus action is finite-dimensional.** Let the torus `T =
(S¹)^ι` act continuously on a compact Hausdorff space `M`, homeomorphic to a space in `Type`, let
`V ⊆ M` be an invariant open set containing the fixed locus, and let `T` act trivially on a space
`A`. Let `i : A → V` and `r : V → A` be continuous equivariant maps with `r ∘ i = id` and `i ∘ r`
joined to the identity of `V` by a homotopy through equivariant maps, as for an equivariant
deformation retraction of `V` onto `A = M^T`. If the homology of `M` over a field `k` of
characteristic zero is finite-dimensional in every degree, then so is that of `A`. -/
theorem finite_singularHomology_of_torus_homotopy (q : ℕ) :
    Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of A)) :=
  (finite_and_sum_bettiNumber_le_of_isOpenEmbedding k V.subtype hV.isOpenEmbedding_subtypeVal
    (fun x hx ↦ ⟨⟨x, hfix (SubMulAction.mem_fixedPoints.2 hx)⟩, rfl⟩) hA i r hi hr hri H hH hM).1 q

/-- **The Betti numbers of the fixed locus of a torus action, in degrees of one parity.** Let the
torus `T = (S¹)^ι` act continuously on a compact Hausdorff space `M`, homeomorphic to a
space in `Type`, with finite-dimensional homology over a field `k` of characteristic zero. Let `V`
be an invariant open neighbourhood of the fixed locus and `A` a space with trivial action, with
continuous equivariant maps `i : A → V` and `r : V → A` such that `r ∘ i = id` and `i ∘ r` is
equivariantly homotopic to the identity of `V`, as in
`TauCeti.finite_singularHomology_of_torus_homotopy`. If the Betti numbers of `M` vanish outside the
finite set `D`, then the sum of the Betti numbers of `A` in finitely many degrees congruent to `p`
modulo `2` is at most the sum of those of `M` in the degrees of `D` congruent to `p`. -/
theorem sum_bettiNumber_filter_modEq_le_of_torus_homotopy {D : Finset ℕ}
    (hD : ∀ q ∉ D, bettiNumber k M q = 0) (s : Finset ℕ) (p : ℕ) :
    ∑ q ∈ s with q ≡ p [MOD 2], bettiNumber k A q ≤
      ∑ q ∈ D with q ≡ p [MOD 2], bettiNumber k M q :=
  (finite_and_sum_bettiNumber_le_of_isOpenEmbedding k V.subtype hV.isOpenEmbedding_subtypeVal
    (fun x hx ↦ ⟨⟨x, hfix (SubMulAction.mem_fixedPoints.2 hx)⟩, rfl⟩) hA i r hi hr hri H hH hM).2
    s D p hD

/-- **The total Betti number of the fixed locus of a torus action is at most that of the space.**
Let the torus `T = (S¹)^ι` act continuously on a compact Hausdorff space `M`, homeomorphic to a
space in `Type`, with finite-dimensional homology over a field `k` of characteristic zero. Let `V`
be an invariant open neighbourhood of the fixed locus and `A` a space with trivial action, with
continuous equivariant maps `i : A → V` and `r : V → A` such that `r ∘ i = id` and `i ∘ r` is
equivariantly homotopic to the identity of `V`, as in
`TauCeti.finite_singularHomology_of_torus_homotopy`. If the Betti numbers of `M` vanish outside the
finite set `D`, then the sum of finitely many Betti numbers of `A` is at most the sum of the Betti
numbers of `M` in the degrees of `D`. -/
theorem sum_bettiNumber_le_of_torus_homotopy {D : Finset ℕ}
    (hD : ∀ q ∉ D, bettiNumber k M q = 0) (s : Finset ℕ) :
    ∑ q ∈ s, bettiNumber k A q ≤ ∑ q ∈ D, bettiNumber k M q :=
  sum_bettiNumber_le_of_isOpenEmbedding_of_torus_homotopy k V.subtype
    hV.isOpenEmbedding_subtypeVal (fun x hx ↦ ⟨⟨x, hfix (SubMulAction.mem_fixedPoints.2 hx)⟩, rfl⟩)
    hA i r hi hr hri H hH hM hD s

end Universe

end TauCeti
