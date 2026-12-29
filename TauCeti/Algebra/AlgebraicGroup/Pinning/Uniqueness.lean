/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Isomorphism
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap

/-!
# Uniqueness of isomorphisms of pinned reductive groups

Let `G` be a smooth reductive group with a pinning `P` (`TauCeti.Pinning`) over a domain `R` of
characteristic zero. This file proves that a homomorphism from `G` to an affine group scheme is
determined by its restriction to the split maximal torus of `P` and by the images of the root
vectors of `P` under its differential. In particular an isomorphism from `G` to another group is
determined by the pinning which it transports to `P`, and an automorphism of `G` which preserves the
pinning `P` is the identity. This is the uniqueness half of the isomorphism theorem for split
reductive groups, over a domain of characteristic zero.

The proof is a computation in `Lie G`. Over a field `k` of characteristic zero, let two
homomorphisms of Lie algebras from `Lie G` to a finite-dimensional Lie algebra agree on `Lie T` and
on the simple root spaces. If `β`, `γ` and `β + γ` are positive roots, then the line `𝔤_{β + γ}` is
spanned by a bracket of root vectors of `β` and `γ`, so by induction the two homomorphisms agree on
all positive root spaces. If `(h, x, y)` is an `sl₂`-triple with `h ∈ Lie T` and `x` a positive root
vector, then the images of `h` and `x` determine the image of `y`, so they agree on the negative
root spaces too. Homomorphisms from the connected group `G` are determined by their differentials in
characteristic zero, and the statement over `R` follows from the one over its fraction field,
because the coordinate ring of `G` is flat over `R`.

Homomorphisms are written contravariantly on coordinate Hopf algebras: `f : L ⟶ H` represents a
homomorphism `Spec H → Spec L`, and `Derivation.dualCotangentMap f.hom` is its differential.

## Main declarations

* `TauCeti.SplitMaximalTorus.lieHom_ext`: a homomorphism from `Lie G` to a finite-dimensional Lie
  algebra is determined by its restrictions to `Lie T` and to the simple root spaces.
* `TauCeti.SplitMaximalTorus.hom_ext_of_isBorelOver`: a homomorphism from `G` is determined by its
  restriction to `T` and by its differential on the simple root spaces.
* `TauCeti.Pinning.hom_ext`: the same for a pinned group, in terms of its root vectors.
* `TauCeti.Pinning.comapOfIso_injective`: **uniqueness of isomorphisms of pinned groups**.
* `TauCeti.Pinning.comapOfIso_eq_self_iff`: an automorphism preserving a pinning is the identity.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25 and Remark 23.26.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §14.2.
-/

public section

open CategoryTheory Module
open scoped TensorProduct

namespace TauCeti

universe u

namespace SplitMaximalTorus

section Field

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

omit [CharZero k] in
/-- A positive root is nonzero and has a nonzero root vector. -/
private theorem IsPositiveRoot.exists_mem_ne_zero {T : SplitMaximalTorus k H r}
    {B : HopfIdeal k H} {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) :
    α ≠ 0 ∧ ∃ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
      x ≠ 0 := by
  have hw := (Derivation.mem_nontrivialAdjointWeights ..).mp ((T.isPositiveRoot_iff B α).mp hα).1
  exact ⟨fun h ↦ hw.1 (ofAdd_eq_one.mpr h), Submodule.exists_mem_ne_zero_of_ne_bot hw.2⟩

variable {M : Type*} [LieRing M] [LieAlgebra k M]
  {φ ψ : Dual k (Bialgebra.CotangentSpace k H) →ₗ⁅k⁆ M}

/-- Two homomorphisms which agree at one nonzero vector of a root space agree on the root space. -/
private theorem eq_on_adjointWeightSpace_of_mem
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0)
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hx₀ : x ≠ 0) (h : φ x = ψ x) :
    ∀ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
      φ y = ψ y := fun y hy ↦ by
  obtain ⟨c, rfl⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH hα hx hx₀ hy
  rw [map_smul, map_smul, h]

/-- Two homomorphisms which agree on the simple root spaces agree on the positive root spaces. -/
private theorem IsPositiveRoot.eq_on_adjointWeightSpace
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal)
    (hsimple : ∀ α, T.IsSimpleRoot B α →
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
        φ x = ψ x)
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) :
    ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
      φ x = ψ x := by
  refine hα.induction (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH)
    hB hBT (p := fun α _ ↦ ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (Multiplicative.ofAdd α), φ x = ψ x) hsimple fun β γ hβ hγ hβγ h₁ h₂ ↦ ?_
  obtain ⟨hβ₀, u, hu, hu₀⟩ := hβ.exists_mem_ne_zero
  obtain ⟨hγ₀, v, hv, hv₀⟩ := hγ.exists_mem_ne_zero
  refine T.eq_on_adjointWeightSpace_of_mem hH hβγ.exists_mem_ne_zero.1
    (Derivation.lie_mem_adjointWeightSpace_ofAdd (A := ULift.{u} (Fin r) →₀ ℤ) rfl hu hv)
    (T.lie_ne_zero_of_mem_adjointWeightSpace hH hβ₀ hγ₀ ?_ hu hu₀ hv hv₀) ?_
  · exact (Submodule.ne_bot_iff _).mpr hβγ.exists_mem_ne_zero.2
  · rw [LieHom.map_lie, LieHom.map_lie, h₁ u hu, h₂ v hv]

/-- **Homomorphisms from the Lie algebra of a reductive group are determined on the torus and the
simple root spaces.** Let `T` be a split maximal torus of a reductive group over a field of
characteristic zero and `B` a Borel subgroup containing `T`. Two homomorphisms from the Lie algebra
of the group to a finite-dimensional Lie algebra are equal if they agree on the weight space of
weight zero, which is `Lie T`, and on the root spaces of the simple roots. -/
theorem lieHom_ext [IsNoetherian k M]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal)
    (htorus : ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1, φ x = ψ x)
    (hsimple : ∀ α, T.IsSimpleRoot B α →
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
        φ x = ψ x) : φ = ψ := by
  have hH' := reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH
  -- In a triple `(h, x, y)` with `x` a positive root vector, `h` and `x` determine `y`.
  have hneg {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) :
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)),
        φ x = ψ x := by
    obtain ⟨hα₀, x, hx, hx₀⟩ := hα.exists_mem_ne_zero
    obtain ⟨h, hh, y, hy, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH hα₀ hx hx₀
    refine T.eq_on_adjointWeightSpace_of_mem hH (neg_ne_zero.mpr hα₀) hy t.f_ne_zero
      (IsSl2TripleOrZero.f_eq_of_isSl2TripleOrZero k (t.isSl2TripleOrZero.map φ) ?_)
    rw [htorus h hh, hα.eq_on_adjointWeightSpace hH hB hBT hsimple x hx]
    exact t.isSl2TripleOrZero.map ψ
  have hall (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
      Derivation.adjointWeightSpace T.coordinateMap.hom χ ≤
        LinearMap.eqLocus (φ : _ →ₗ[k] M) (ψ : _ →ₗ[k] M) := by
    obtain ⟨α, rfl⟩ := Multiplicative.ofAdd.surjective χ
    intro x hx
    rw [LinearMap.mem_eqLocus]
    by_cases hχ : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom
    · by_cases hB' : T.IsPositiveRoot B α
      · exact hB'.eq_on_adjointWeightSpace hH hB hBT hsimple x hx
      · refine hneg ((T.isPositiveRoot_neg_iff hH' hB hBT hχ).mpr hB') x ?_
        rwa [neg_neg α]
    · by_cases h1 : Multiplicative.ofAdd α = 1
      · exact htorus x (h1 ▸ hx)
      · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights h1 hχ,
          Submodule.mem_bot] at hx
        rw [hx, map_zero, map_zero]
  ext1 x
  have hx : x ∈ ⨆ χ, Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
    -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
    let _ := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
    rw [(Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSup_eq_top]
    exact Submodule.mem_top
  exact iSup_le hall hx

/-- `hom_ext_of_isBorelOver` over a field, for a target of finite type. -/
private theorem hom_ext_of_finiteType {L : CommHopfAlgCat.{u} k} [Algebra.FiniteType k L]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) {f g : L ⟶ H}
    (htorus : f ≫ T.coordinateMap = g ≫ T.coordinateMap)
    (hsimple : ∀ α, T.IsSimpleRoot B α →
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
        Derivation.dualCotangentMap f.hom x = Derivation.dualCotangentMap g.hom x) : f = g := by
  refine CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
    hH.geometricallyConnected f g ?_
  let e := Derivation.cotangentDualLieEquiv (R := k) (H := H)
  suffices h : (derivationCompLieHom (B := k) f.hom).comp e.toLieHom =
      (derivationCompLieHom (B := k) g.hom).comp e.toLieHom by
    ext1 d
    simpa using LieHom.congr_fun h (e.symm d)
  refine T.lieHom_ext hH hB hBT (fun x hx ↦ ?_) fun α hα x hx ↦ ?_
  · rw [T.mem_adjointWeightSpace_one_iff hH, lieSubalgebra_definingIdeal, LieHom.mem_range] at hx
    obtain ⟨d, hd⟩ := hx
    simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, e, Derivation.cotangentDualLieEquiv_apply,
      ← hd]
    rw [← LieHom.comp_apply, ← LieHom.comp_apply, ← derivationCompLieHom_comp,
      ← derivationCompLieHom_comp, ← CommHopfAlgCat.hom_comp, ← CommHopfAlgCat.hom_comp, htorus]
  · simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, e, Derivation.cotangentDualLieEquiv_apply,
      derivationCompLieHom_apply, ← Derivation.cotangentLinearEquiv_dualCotangentMap,
      hsimple α hα x hx]

/-- `hom_ext_of_isBorelOver` over a field. The target is a limit of groups of finite type. -/
private theorem hom_ext_of_field {L : CommHopfAlgCat.{u} k}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) {f g : L ⟶ H}
    (htorus : f ≫ T.coordinateMap = g ≫ T.coordinateMap)
    (hsimple : ∀ α, T.IsSimpleRoot B α →
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
        Derivation.dualCotangentMap f.hom x = Derivation.dualCotangentMap g.hom x) : f = g := by
  ext x
  obtain ⟨L', _, i, -, hx⟩ :=
    CommHopfAlgCat.exists_finiteType_injective_range_contains L {x} (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := hx rfl
  have h : i ≫ f = i ≫ g := T.hom_ext_of_finiteType hH hB hBT
    (by rw [Category.assoc, htorus, Category.assoc]) fun α hα x hx ↦ by
      rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp, Derivation.dualCotangentMap_comp,
        Derivation.dualCotangentMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        hsimple α hα x hx]
  exact congr($(h).hom y)

end Field

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ}

/-- **Homomorphisms from a reductive group are determined on the torus and the simple root
spaces.** Let `T` be a split maximal torus of a reductive group over a domain of
characteristic zero and `B` a Borel subgroup containing `T`. Two homomorphisms from the group to an
affine group scheme are equal if their restrictions to `T` agree and their differentials agree on
the root spaces of the simple roots. -/
theorem hom_ext_of_isBorelOver {L : CommHopfAlgCat.{u} R}
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (T : SplitMaximalTorus R H r) {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) {f g : L ⟶ H}
    (htorus : f ≫ T.coordinateMap = g ≫ T.coordinateMap)
    (hsimple : ∀ α, T.IsSimpleRoot B α →
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
        Derivation.dualCotangentMap f.hom x = Derivation.dualCotangentMap g.hom x) : f = g := by
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  have : Algebra.Smooth R H := hH.smooth
  have := Algebra.Smooth.flat R H
  refine CommHopfAlgCat.baseChangeMap_injective_hom (K := K)
    (FaithfulSMul.algebraMap_injective R K) ?_
  refine (T.baseChange K).hom_ext_of_field (hH.baseChange K).reductiveCommHopfAlgProperty
    (hB.baseChange K) ?_ ?_ fun α hα x hx ↦ ?_
  · rw [definingIdeal_baseChange]
    exact CommHopfAlgCat.baseChangeHopfIdeal_mono hBT
  · rw [baseChange_coordinateMap, ← Category.assoc, ← Category.assoc,
      ← CommHopfAlgCat.baseChangeFunctor_map, ← CommHopfAlgCat.baseChangeFunctor_map,
      ← CommHopfAlgCat.baseChangeFunctor_map, ← Functor.map_comp, ← Functor.map_comp, htorus]
  · rw [isSimpleRoot_baseChange_iff] at hα
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp
      ((T.adjointWeightSpace_baseChange K (Multiplicative.ofAdd α)).le hx)
    clear hx
    rw [Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      simpa only [CommHopfAlgCat.hom_baseChangeMap, LinearEquiv.coe_toLinearMap,
        TensorProduct.mk_apply] using
        Derivation.dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul_congr
          (hsimple α hα x hx) 1
    | zero => simp only [map_zero]
    | add z w _ _ hz hw => simp only [map_add, hz, hw]
    | smul c z _ hz => simp only [map_smul, hz]

end SplitMaximalTorus

namespace Pinning

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H L : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ}

/-- **A homomorphism from a pinned group is determined by its restriction to the torus and by the
images of the root vectors**, over a domain of characteristic zero. No condition is needed on the
target `Spec L`. -/
theorem hom_ext (P : Pinning R H r) {f g : L ⟶ H}
    (htorus : f ≫ P.torus.coordinateMap = g ≫ P.torus.coordinateMap)
    (hroot : ∀ α, Derivation.dualCotangentMap f.hom (P.rootVector α) =
      Derivation.dualCotangentMap g.hom (P.rootVector α)) : f = g :=
  P.torus.hom_ext_of_isBorelOver P.reductive P.isBorel P.borel_le_torus htorus fun α hα x hx ↦ by
    obtain ⟨c, hc⟩ := (P.rootSpaceEquiv ⟨α, hα⟩).surjective ⟨x, hx⟩
    obtain rfl : c • P.rootVector ⟨α, hα⟩ = x := by rw [← coe_rootSpaceEquiv_apply, hc]
    rw [map_smul, map_smul, hroot]

variable [Algebra.FiniteType R L] [Algebra.Smooth R L]

/-- **Uniqueness of isomorphisms of pinned groups.** Over a domain of characteristic zero, an
isomorphism of a group `Spec H` with a pinned group is determined by the pinning of `Spec H` which
it gives by transport. So for pinnings `P` of `Spec L` and `Q` of `Spec H` there is at most one
isomorphism `e` such that `P.comapOfIso e = Q`. -/
theorem comapOfIso_injective (P : Pinning R L r) :
    Function.Injective fun e : H ≅ L ↦ P.comapOfIso e := fun e f h ↦ by
  dsimp only at h
  ext1
  refine P.hom_ext ?_ fun α ↦ ?_
  · simpa only [comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap] using
      congrArg (fun Q : Pinning R H r ↦ Q.torus.coordinateMap) h
  · have he := (P.isSimpleRoot_comapOfIso_iff e α.val).mpr α.property
    have hf := (P.isSimpleRoot_comapOfIso_iff f α.val).mpr α.property
    simpa only [comapOfIso_rootVector] using rootVector_congr h α.val he hf

/-- **An automorphism of a reductive group which preserves a pinning is the identity**, over a
domain of characteristic zero. -/
@[simp]
theorem comapOfIso_eq_self_iff (P : Pinning R H r) {σ : H ≅ H} :
    P.comapOfIso σ = P ↔ σ = Iso.refl H := by
  nth_rw 2 [← P.comapOfIso_refl]
  exact P.comapOfIso_injective.eq_iff

end Pinning

end TauCeti
