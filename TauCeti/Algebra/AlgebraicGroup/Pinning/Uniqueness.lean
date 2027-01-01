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
determined by the pinning of that group to which it transports `P`, and an automorphism of `G` which
preserves the pinning `P` is the identity. This is the uniqueness half of the isomorphism theorem
for split reductive groups, over a domain of characteristic zero.

The proof is a computation in `Lie G`. Over a field `k` of characteristic zero, let two
homomorphisms of Lie algebras from `Lie G` to a finite-dimensional Lie algebra agree on `Lie T` and
on the simple root spaces. If `(h, x, y)` is an `sl₂`-triple with `h ∈ Lie T` and `x` a simple root
vector, then the images of `h` and `x` determine the image of `y`, so the two homomorphisms agree on
the root spaces of the negatives of the simple roots too. These spaces and `Lie T` generate `Lie G`
(`TauCeti.SplitMaximalTorus.eq_top_of_adjointWeightSpace_le`). Homomorphisms from the connected
group `G` are determined by their differentials in characteristic zero, and the statement over `R`
follows from the one over its fraction field, because the coordinate ring of `G` is flat over `R`.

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

variable {M : Type*} [LieRing M] [LieAlgebra k M]
  {φ ψ : Dual k (Bialgebra.CotangentSpace k H) →ₗ⁅k⁆ M}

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
  -- The Lie subalgebra on which `φ` and `ψ` agree.
  let S : LieSubalgebra k (Dual k (Bialgebra.CotangentSpace k H)) :=
    { LinearMap.eqLocus (φ : _ →ₗ[k] M) (ψ : _ →ₗ[k] M) with
      lie_mem' := fun hx hy ↦ LinearMap.mem_eqLocus.mpr <| by
        rw [LieHom.coe_toLinearMap, LieHom.coe_toLinearMap, LieHom.map_lie, LieHom.map_lie]
        exact congrArg₂ _ (LinearMap.mem_eqLocus.mp hx) (LinearMap.mem_eqLocus.mp hy) }
  suffices h : S = ⊤ from
    LieHom.ext fun x ↦ LinearMap.mem_eqLocus.mp (h.ge (LieSubalgebra.mem_top x))
  refine T.eq_top_of_adjointWeightSpace_le hH hB hBT htorus
    fun α hα ↦ ⟨hsimple α hα, fun z hz ↦ ?_⟩
  -- In a triple `(h, x, y)` with `x` a simple root vector, `h` and `x` determine `y`.
  have hα₀ := hα.isPositiveRoot.ne_zero
  obtain ⟨x, hx, hx₀⟩ := hα.isPositiveRoot.exists_mem_ne_zero
  obtain ⟨h, hh, y, hy, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH hα₀ hx hx₀
  obtain ⟨c, rfl⟩ :=
    T.exists_smul_eq_of_mem_adjointWeightSpace hH (neg_ne_zero.mpr hα₀) hy t.f_ne_zero hz
  refine S.smul_mem c (IsSl2TripleOrZero.f_eq_of_isSl2TripleOrZero k (t.isSl2TripleOrZero.map φ) ?_)
  rw [htorus h hh, hsimple α hα x hx]
  exact t.isSl2TripleOrZero.map ψ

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
    simpa only [LieHom.comp_apply, LieEquiv.coe_toLieHom, derivationCompLieHom_apply,
      LieEquiv.apply_symm_apply] using LieHom.congr_fun h (e.symm d)
  refine T.lieHom_ext hH hB hBT (fun x hx ↦ ?_) fun α hα x hx ↦ ?_
  · rw [T.mem_adjointWeightSpace_one_iff hH, lieSubalgebra_definingIdeal, LieHom.mem_range] at hx
    obtain ⟨d, hd⟩ := hx
    have h := LieHom.congr_fun
      (congrArg (fun q : L ⟶ _ ↦ derivationCompLieHom (B := k) q.hom) htorus) d
    simpa only [CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, LieHom.comp_apply, hd, e,
      LieEquiv.coe_toLieHom, Derivation.cotangentDualLieEquiv_apply] using h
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
      simp only [CommHopfAlgCat.hom_comp, Derivation.dualCotangentMap_comp, LinearMap.comp_apply,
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
  · have h := congrArg (CommHopfAlgCat.baseChangeFunctor (K := K)).map htorus
    rw [Functor.map_comp, Functor.map_comp] at h
    simpa only [baseChange_coordinateMap, CommHopfAlgCat.baseChangeFunctor_map] using
      (reassoc_of% h) _
  · rw [isSimpleRoot_baseChange_iff] at hα
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp
      ((T.adjointWeightSpace_baseChange K (Multiplicative.ofAdd α)).le hx)
    rw [Submodule.baseChange_eq_span] at hz
    let e := (Derivation.cotangentDualBaseChangeEquiv R K H).toLinearMap
    refine LinearMap.eqOn_span
      (f := Derivation.dualCotangentMap (CommHopfAlgCat.baseChangeMap (K := K) f).hom ∘ₗ e)
      (g := Derivation.dualCotangentMap (CommHopfAlgCat.baseChangeMap (K := K) g).hom ∘ₗ e) ?_ hz
    rintro _ ⟨x, hx, rfl⟩
    exact Derivation.dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul_congr
      (hsimple α hα x hx) 1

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

/-- Two isomorphisms transport a pinning to the same pinning exactly when they are equal, over a
domain of characteristic zero. -/
@[simp]
theorem comapOfIso_inj (P : Pinning R L r) {e f : H ≅ L} :
    P.comapOfIso e = P.comapOfIso f ↔ e = f :=
  P.comapOfIso_injective.eq_iff

/-- **An automorphism of a reductive group which preserves a pinning is the identity**, over a
domain of characteristic zero. -/
@[simp]
theorem comapOfIso_eq_self_iff (P : Pinning R H r) {σ : H ≅ H} :
    P.comapOfIso σ = P ↔ σ = Iso.refl H := by
  nth_rw 2 [← P.comapOfIso_refl]
  exact P.comapOfIso_inj

end Pinning

end TauCeti
