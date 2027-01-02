/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Pair
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Borel.Reduction
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Centralizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Frobenius.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Solvable.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Characteristic
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# Borel subgroups and maximal tori over a finite field

Let `G` be an affine group of finite type over a finite field `k`, with algebraic closure `K`. This
file proves that `G` has a Borel subgroup defined over `k`, and a maximal torus defined over `k`
inside it, and that all such pairs are conjugate under `G(k)`. For a connected reductive group this
says that `G` is quasi-split. The group `G` need not be reductive, connected or reduced, because all
Borel subgroups of `G_K` lie in the identity component `S` of the reduction of `G`, which is a
smooth connected group over `k`.

The proofs apply Lang's theorem to `S`, in the form of the two principles of
`TauCeti.Algebra.AlgebraicGroup.Frobenius.Conjugation`.

* *Existence.* Let `T ⊆ B` be a maximal torus and a Borel subgroup of `G_K`. The Frobenius
  automorphism `σ` of `K` carries them to another such pair, which is conjugate to `(T, B)` by a
  `K`-point of `S`. Hence some conjugate of the pair `(T, B)` is defined over `k`.
* *Conjugacy of Borel subgroups.* Borel subgroups of `S_K` are their own normalizers and are
  connected, so two of them that are defined over `k` are conjugate under `S(k)`.
* *Conjugacy of pairs.* By the previous step it is enough to compare two maximal tori of one Borel
  subgroup `B`. In the connected solvable group `B_K` the normalizer of a maximal torus is its
  centralizer, which is connected, so the two tori are conjugate under `B(k)`.

A torus of `G` that is maximal among the tori defined over `k` is a maximal torus of `G_K`: apply
the existence theorem to its centralizer. So the maximality of the torus in a
`TauCeti.BorelPair` can be tested over `k` or over `K`.

Closed subgroups are cut out by Hopf ideals, with the order reversed.

## Main results

* `TauCeti.HopfIdeal.exists_isBorel_of_finite`: `G` has a Borel subgroup over `k`.
* `TauCeti.HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_iff_of_finite`: a closed subgroup of `G` is
  a maximal torus over `k` exactly when it is one over a given algebraic extension.
* `TauCeti.HopfIdeal.IsBorel.exists_conjugate_eq_of_finite`: Borel subgroups over `k` are conjugate
  under `G(k)`.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_quotientPointsSubgroup_conjugate_eq_of_finite`:
  maximal tori of `G` that lie in a smooth connected solvable subgroup `B` are conjugate under
  `B(k)`.
* `TauCeti.BorelPair.nonempty_of_finite` and `TauCeti.BorelPair.exists_conjugate_eq_of_finite`:
  pairs of a maximal torus in a Borel subgroup exist over `k` and are conjugate under `G(k)`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555-563.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Proposition 16.6.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u

variable {k : Type u} [Field k] [Finite k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace HopfIdeal

variable (H) in
/-- The existence theorem, with the maximality of the torus stated over the algebraic closure. -/
private theorem exists_isBorel_isMaximalTorus_baseChange :
    ∃ B T : HopfIdeal k H, IsBorel k H.obj B ∧
      IsMaximalTorus (AlgebraicClosure k) (CommHopfAlgCat.baseChange H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal T) ∧ B ≤ T := by
  have := Fintype.ofFinite k
  let K := AlgebraicClosure k
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let σ := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k K
  obtain ⟨T, hT⟩ := exists_isMaximalTorus G
  obtain ⟨B, hBT, hB⟩ := hT.exists_isBorelOverAlgClosed_le
  have hS {C : HopfIdeal K G} (hC : IsBorelOverAlgClosed K G C) :
      CommHopfAlgCat.baseChangeHopfIdeal (reduction k H).identityComponent ≤ C :=
    ((isBorelOverAlgClosed_iff _ _ _).mp
      hC).2.prop.baseChangeHopfIdeal_identityComponent_reduction_le
  -- The pair `(T, B)` and its transform by `σ` are conjugate by a `K`-point of `(G_red)°`.
  have hσB := hB.mapScalarsHopfIdeal (σ : K →ₐ[k] K)
  obtain ⟨g, hg, hgB, hgT⟩ :=
    hB.exists_mem_quotientPointsSubgroup_conjugate_eq_and_conjugate_eq hσB (hS hB) (hS hσB) hT
      (hT.mapScalarsHopfIdeal_algEquiv σ) hBT (CommHopfAlgCat.mapScalarsHopfIdeal_mono _ hBT)
  obtain ⟨x, -, J, hJ⟩ := FiniteField.exists_baseChangeHopfIdeal_eq_conjugate
    (reduction k H).geometricallyConnected_identityComponent (I := ![B, T]) hg
    (Fin.forall_fin_two.mpr ⟨hgB, hgT⟩)
  refine ⟨J 0, J 1, ?_, ?_, ?_⟩
  · exact (isBorel_iff_isBorelOverAlgClosed_baseChange _ _ _).mpr ((hJ 0).symm ▸ hB.conjugate x)
  · exact (hJ 1).symm ▸ hT.conjugate x
  · rw [← CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := K), hJ, hJ]
    exact conjugate_mono x hBT

variable (H) in
/-- **Every affine group of finite type over a finite field has a Borel subgroup over that field.**
In particular, a connected reductive group over a finite field is quasi-split. -/
theorem exists_isBorel_of_finite : ∃ B : HopfIdeal k H, IsBorel k H.obj B :=
  let ⟨B, _, hB, _⟩ := exists_isBorel_isMaximalTorus_baseChange H
  ⟨B, hB⟩

/-- Let `M` be a closed subgroup of `G`. A maximal torus of `G_K` contained in `M_K` is conjugate,
by a `K`-point of `M`, to one defined over `k`. -/
private theorem IsMaximalTorus.exists_conjugate_eq_baseChangeHopfIdeal {M : HopfIdeal k H}
    {C : HopfIdeal (AlgebraicClosure k) (CommHopfAlgCat.baseChange H.obj)}
    (hC : IsMaximalTorus (AlgebraicClosure k) (CommHopfAlgCat.baseChange H.obj) C)
    (hMC : CommHopfAlgCat.baseChangeHopfIdeal M ≤ C) :
    ∃ g : WithConv (AlgebraicClosure k ⊗[k] H →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup _
        (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) M)
        (.of (AlgebraicClosure k) (AlgebraicClosure k)) ∧
      ∃ J : HopfIdeal k H, C.conjugate g = CommHopfAlgCat.baseChangeHopfIdeal J := by
  let K := AlgebraicClosure k
  let Q := FiniteTypeCommHopfAlgCat.quotient H M
  let φ := (CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient H.obj M)).hom
  have hφ : Function.Surjective φ :=
    CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ M)
  have hCφ : (C.map φ).comapOfSurjective φ hφ = C := by
    have : RingHomSurjective (φ : K ⊗[k] H →+* K ⊗[k] Q) := ⟨hφ⟩
    rw [comapOfSurjective_map, sup_eq_left,
      CommHopfAlgCat.kerOfSurjective_baseChangeMap_mkQuotient]
    exact hMC
  -- The existence theorem for `M` gives a maximal torus `J` of `M_K` over `k`.
  obtain ⟨-, J, -, hJ, -⟩ := exists_isBorel_isMaximalTorus_baseChange Q
  obtain ⟨z, hz⟩ := (IsMaximalTorus.of_comapOfSurjective
    (FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) (FiniteTypeCommHopfAlgCat.mkQuotient H M)) hφ
    (hCφ.symm ▸ hC)).exists_conjugate_eq hJ
  refine ⟨toConv (z.ofConv.comp φ.toAlgHom), ?_,
    J.comapOfSurjective (CommHopfAlgCat.mkQuotient H.obj M).hom
      (CommHopfAlgCat.mkQuotient_surjective _ M), ?_⟩
  · rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    rw [ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
      (CommHopfAlgCat.mem_baseChangeHopfIdeal_iff M x).mp hx, map_zero]
  · rw [CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective, ← hz, ← conjugate_comapOfSurjective]
    exact congrArg (HopfIdeal.conjugate · _) hCφ.symm

/-- Over a finite field, a maximal torus stays maximal over the algebraic closure. -/
private theorem IsMaximalTorus.baseChange_algebraicClosure_of_finite {I : HopfIdeal k H}
    (hI : IsMaximalTorus k H.obj I) :
    IsMaximalTorus (AlgebraicClosure k) (CommHopfAlgCat.baseChange H.obj)
      (CommHopfAlgCat.baseChangeHopfIdeal I) := by
  let K := AlgebraicClosure k
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  -- A maximal torus `C` of `G_K` containing the torus `T_K` lies in the centralizer of `T_K`.
  obtain ⟨C, hCI, hC⟩ := exists_isMaximalTorus_le G
    (torusCommHopfAlgProperty.quotient_baseChangeHopfIdeal K hI.torus)
  have hMC : CommHopfAlgCat.baseChangeHopfIdeal (K := K)
      (BialgHom.centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom I.toIdeal)) ≤ C := by
    have : Coalgebra.IsCocomm K (CommHopfAlgCat.quotient G.obj C) := hC.torus.isCocomm K _
    rw [baseChangeHopfIdeal_centralizerHopfIdeal_mkBialgHom]
    exact centralizerHopfIdeal_mkBialgHom_le_of_le hCI
  -- So a point `g` centralizing `T_K` conjugates `C` to a torus `J` over `k`, which contains `T`.
  obtain ⟨g, hg, J, hJ⟩ := hC.exists_conjugate_eq_baseChangeHopfIdeal hMC
  rw [baseChangeHopfIdeal_centralizerHopfIdeal_mkBialgHom] at hg
  have hgI := conjugate_eq_self_of_mem_centralizerPoints
    (mem_centralizerPoints_iff_mem_quotientPointsSubgroup.mpr hg)
  have hJK : IsMaximalTorus K G.obj (CommHopfAlgCat.baseChangeHopfIdeal J) := hJ ▸ hC.conjugate g
  have hJI : J ≤ I := by
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := K), ← hJ, ← hgI]
    exact conjugate_mono g hCI
  -- As `T` is maximal over `k`, it is equal to `J`.
  rwa [← le_antisymm hJI (((isMaximalTorus_iff _ _ _).mp hI).2 _
    (.of_quotient_baseChangeHopfIdeal hJK.torus) hJI)]

/-- **Over a finite field, a maximal torus stays maximal over every extension field.** -/
theorem IsMaximalTorus.baseChange_of_finite {I : HopfIdeal k H} (hI : IsMaximalTorus k H.obj I)
    (K : Type u) [Field K] [Algebra k K] :
    IsMaximalTorus K (CommHopfAlgCat.baseChange H.obj) (CommHopfAlgCat.baseChangeHopfIdeal I) := by
  -- Embed the algebraic closure of `k` into that of `K`, and descend from there to `K`.
  let f : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := f.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have h := (isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (AlgebraicClosure K)).mp
    (hI.baseChange_algebraicClosure_of_finite.baseChange (AlgebraicClosure K))
  exact .of_baseChange_of_isAlgebraic
    ((isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (AlgebraicClosure K)).mpr h)

/-- **Over a finite field, the maximal tori of `G` over `k` are the closed subgroups that become
maximal tori over a given algebraic extension**, for instance over the algebraic closure. -/
theorem isMaximalTorus_baseChangeHopfIdeal_iff_of_finite {K : Type u} [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] {I : HopfIdeal k H} :
    IsMaximalTorus K (CommHopfAlgCat.baseChange H.obj) (CommHopfAlgCat.baseChangeHopfIdeal I) ↔
      IsMaximalTorus k H.obj I :=
  ⟨.of_baseChange_of_isAlgebraic, fun hI ↦ hI.baseChange_of_finite K⟩

/-- Conjugacy of Borel subgroups over a finite field, for a smooth connected group. -/
private theorem IsBorel.exists_conjugate_eq_of_smooth [Algebra.Smooth k H]
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) {I J : HopfIdeal k H}
    (hI : IsBorel k H.obj I) (hJ : IsBorel k H.obj J) :
    ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J := by
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H
  have : Algebra.Smooth (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H) := inferInstance
  have : ConnectedSpace (PrimeSpectrum G) :=
    (geometricallyConnectedCommHopfAlgProperty.baseChange k _ H.obj hH).connectedSpace
  have hIK := (isBorel_iff_isBorelOverAlgClosed_baseChange _ _ _).mp hI
  have hJK := (isBorel_iff_isBorelOverAlgClosed_baseChange _ _ _).mp hJ
  exact FiniteField.exists_conjugate_eq_of_baseChangeHopfIdeal_conjugate_eq
    hI.isBorelCandidate.geometricallyConnected
    (fun n ↦ hIK.conjugate_eq_self_iff_of_smooth_of_connectedSpace) (hIK.exists_conjugate_eq hJK)

/-- **Borel subgroups over a finite field `k` are conjugate under `G(k)`.** -/
theorem IsBorel.exists_conjugate_eq_of_finite {I J : HopfIdeal k H} (hI : IsBorel k H.obj I)
    (hJ : IsBorel k H.obj J) : ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J := by
  -- Both lie in the smooth connected group `(G_red)°` and are Borel subgroups of it.
  have hSI := hI.isBorelCandidate.identityComponent_reduction_le
  have hSJ := hJ.isBorelCandidate.identityComponent_reduction_le
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H (reduction k H)) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _)
  have := (reduction k H).smooth_identityComponent
  obtain ⟨g, -, hg⟩ := exists_mem_quotientPointsSubgroup_conjugate_eq_of_map hSI hSJ
    ((hI.map_of_le hSI).exists_conjugate_eq_of_smooth
      (reduction k H).geometricallyConnected_identityComponent (hJ.map_of_le hSJ))
  exact ⟨g, hg⟩

/-- Conjugacy of maximal tori over a finite field, for a smooth connected solvable group. -/
private theorem IsMaximalTorus.exists_conjugate_eq_of_isBorelCandidate_bot
    (hH : IsBorelCandidate k H ⊥) {I J : HopfIdeal k H}
    (hI : IsMaximalTorus (AlgebraicClosure k) (CommHopfAlgCat.baseChange H.obj)
      (CommHopfAlgCat.baseChangeHopfIdeal I))
    (hJ : IsMaximalTorus (AlgebraicClosure k) (CommHopfAlgCat.baseChange H.obj)
      (CommHopfAlgCat.baseChangeHopfIdeal J)) :
    ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J := by
  let K := AlgebraicClosure k
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  have hGr : IsSolvableRadicalCandidate G ⊥ := by
    have h := (hH.isSolvableRadicalCandidate_of_isNormal isNormal_bot).baseChange (K := K)
    rwa [CommHopfAlgCat.baseChangeHopfIdeal_bot] at h
  obtain ⟨hGc, hGs, -⟩ := (isSolvableRadicalCandidate_bot_iff G).mp hGr
  have : ConnectedSpace (PrimeSpectrum G) := hGc.connectedSpace
  refine FiniteField.exists_conjugate_eq_of_baseChangeHopfIdeal_conjugate_eq (K := K)
    (M := BialgHom.centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom I.toIdeal)) ?_
    (fun n ↦ ?_) (IsMaximalTorus.exists_conjugate_eq (H := G) hI hJ)
  · refine geometricallyConnectedCommHopfAlgProperty.of_baseChange k K _
      ((geometricallyConnectedCommHopfAlgProperty K).prop_of_iso
        (CommHopfAlgCat.quotientBaseChangeIso (K := K) _) ?_)
    exact (baseChangeHopfIdeal_centralizerHopfIdeal_mkBialgHom (S := K) I).symm ▸
      (IsMaximalTorus.isBorelCandidate_centralizerHopfIdeal (H := G) hI).geometricallyConnected
  · rw [baseChangeHopfIdeal_centralizerHopfIdeal_mkBialgHom]
    exact (conjugate_eq_self_iff_mem_centralizerPoints_of_multiplicativeType (H := G)
      hGr.isBorelCandidate bot_le (hI.torus.multiplicativeType _ _)
      (by rw [CommHopfAlgCat.quotientPointsSubgroup_bot]; exact Subgroup.mem_top n)).trans
        mem_centralizerPoints_iff_mem_quotientPointsSubgroup

/-- **Maximal tori of `G` over a finite field `k` that lie in a smooth connected solvable subgroup
`B` of `G` are conjugate under `B(k)`.** -/
theorem IsMaximalTorus.exists_mem_quotientPointsSubgroup_conjugate_eq_of_finite
    {B I J : HopfIdeal k H} (hI : IsMaximalTorus k H.obj I) (hJ : IsMaximalTorus k H.obj J)
    (hB : IsBorelCandidate k H B) (hBI : B ≤ I) (hBJ : B ≤ J) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k), I.conjugate g = J := by
  refine exists_mem_quotientPointsSubgroup_conjugate_eq_of_map hBI hBJ
    (IsMaximalTorus.exists_conjugate_eq_of_isBorelCandidate_bot ?_
      (isMaximalTorus_baseChangeHopfIdeal_map_of_le (hI.baseChange_of_finite _) hBI)
      (isMaximalTorus_baseChangeHopfIdeal_map_of_le (hJ.baseChange_of_finite _) hBJ))
  exact ((isSolvableRadicalCandidate_bot_iff _).mpr ⟨hB.geometricallyConnected,
    (smoothCommHopfAlgProperty_iff _).mp hB.smooth, hB.geometricallySolvable⟩).isBorelCandidate

end HopfIdeal

namespace BorelPair

open HopfIdeal

variable (H) in
/-- **Every affine group of finite type over a finite field has a Borel subgroup and a maximal torus
in it, both defined over that field.** -/
theorem nonempty_of_finite : Nonempty (BorelPair H) :=
  let ⟨B, T, hB, hT, hBT⟩ := exists_isBorel_isMaximalTorus_baseChange H
  ⟨⟨B, T, hB, isMaximalTorus_baseChangeHopfIdeal_iff_of_finite.mp hT, hBT⟩⟩

/-- **The pairs of a maximal torus in a Borel subgroup of `G`, both defined over a finite field `k`,
are conjugate under `G(k)`.** -/
theorem exists_conjugate_eq_of_finite (P Q : BorelPair H) :
    ∃ g : WithConv (H →ₐ[k] k), P.borel.conjugate g = Q.borel ∧ P.torus.conjugate g = Q.torus := by
  obtain ⟨g, hg⟩ := P.isBorel.exists_conjugate_eq_of_finite Q.isBorel
  -- The conjugate of the torus of `P` and the torus of `Q` lie in the Borel subgroup of `Q`.
  obtain ⟨b, hb, hbT⟩ :=
    (P.isMaximalTorus.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq_of_finite
      Q.isMaximalTorus Q.isBorel.isBorelCandidate (hg ▸ conjugate_mono g P.borel_le_torus)
      Q.borel_le_torus
  exact ⟨b * g, by rw [conjugate_mul, hg, conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb],
    by rw [conjugate_mul, hbT]⟩

end BorelPair

end TauCeti
