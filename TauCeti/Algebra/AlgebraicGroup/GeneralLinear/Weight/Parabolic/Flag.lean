/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Grassmannian.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Basic
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# `GL_N` modulo the stabilizer of a coordinate flag is a flag scheme

Let `R` be a commutative ring and `S₀ ⊆ S₁ ⊆ ⋯ ⊆ S_(m-1)` an increasing family of sets of
coordinates of `Rᴺ`. Write `F_S` for the coordinate subspace of the vectors supported on `S`, so
that `F_(S₀) ⊆ ⋯ ⊆ F_(S_(m-1))` is a flag of free direct summands. Let `w` be a weight whose
weight parabolic `P_w` is the stabilizer of this flag: `w i < w j` exactly when some `S_l` contains
`j` but not `i`. This file proves that the orbit map `g ↦ (g · F_(S_l))_l` identifies the fppf
homogeneous quotient `GL_N / P_w` with the flag scheme
`TauCeti.AlgebraicGeometry.flagScheme R Rᴺ q` of nested submodules with quotient ranks
`q l = #(S_l)ᶜ`:

```text
GL_N / P_w ≅ Fl(q, Rᴺ).
```

In particular, for a label `J` of the simple reflections of `GL_(n+1)`, the quotient by the standard
parabolic `P_J` is the scheme of partial flags with dimensions `{a + 1 | a ∉ J}`; the empty label
gives the full flag scheme `GL_(n+1)/B`, and the full label gives the point.

As for Grassmannians (`TauCeti.GeneralLinear.fppfHomogeneousQuotientIsoGrassmannian`), the
isomorphism comes from the recognition criterion
`TauCeti.CommHopfAlgCat.isIso_fppfHomogeneousQuotientHomEquiv_symm`. Two matrices give the same
flag exactly when they give the same Grassmannian point at every step, which is the block condition
cutting out `P_w`. The local surjectivity of the orbit map is proved one step at a time. Suppose
that `g · F_(S_l) = W_l` for the steps `l < k`, and let `U` be the union of the `S_l`, `l < k`.
Then `W_k` contains the vectors `g eⱼ`, `j ∈ U`. On a standard chart of `W_k` at vectors
`g e_(σ i)` with `σ i ∉ U`, an explicit automorphism of `Aᴺ` fixing the `eⱼ`, `j ∈ U`, carries
`g⁻¹ W_k` onto `F_(S_k)` (`LinearMap.exists_linearEquiv_forall_eq_zero_iff`). The corresponding
matrix `h` of the inverse automorphism carries `F_(S_k)` onto `g⁻¹ W_k` and fixes the earlier
steps, so `g h` lifts the first `k + 1` steps. These charts cover
`Spec A`, so each step needs one faithfully flat, finitely presented extension, the product of
the localizations of a finite Zariski cover
(`TauCeti.GeneralLinear.exists_faithfullyFlat_grassmannianOrbitPoint_mul_eq`); the steps compose.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `exists_faithfullyFlat_grassmannianOrbitPoint_eq_flag`: every flag of the given ranks becomes
  an orbit flag after a faithfully flat, finitely presented extension.
* `flagOrbitPoints`: the orbit map on functors of points, locally surjective for the fppf
  topology (`isLocallySurjective_flagOrbitPoints`).
* `fppfHomogeneousQuotientIsoFlagScheme`: **`GL_N / P_w` is represented by the flag scheme.**
* `fppfHomogeneousQuotientStandardWeightIsoFlagScheme`: `GL_(n+1)/P_J` is the scheme of partial
  flags with dimensions `{a + 1 | a ∉ J}`.
* `fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme`: `GL_(n+1)/B` is the scheme of full
  flags, with quotient ranks `n - l`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c and Proposition 5.22 for homogeneous quotients.
* M. Brion, *Lectures on the geometry of flag varieties*, §1.2, for flag varieties as homogeneous
  spaces of `GL_N`.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §30.1, for the standard parabolics.
-/

public section

open CategoryTheory AlgebraicGeometry Matrix Module Module.Grassmannian TensorProduct

namespace TauCeti.GeneralLinear

universe u v

section Lift

variable {R : Type u} [CommRing R] {N : ℕ} {A : Type v} [CommRing A] [Algebra R A]

variable (R) in
/-- **Flags lift to `GL_N` fppf-locally.** Let `S₀ ⊆ ⋯ ⊆ S_(m-1)` be an increasing family of
coordinate sets and `W₀ ⊆ ⋯ ⊆ W_(m-1)` a flag of points of the Grassmannians of quotients of
ranks `#(S_l)ᶜ` of `A ⊗[R] Rᴺ`. After a faithfully flat, finitely presented extension `φ : A → B`,
there is an invertible matrix `g` with `g · F_(S_l) = W_l` for every `l`. -/
theorem exists_faithfullyFlat_grassmannianOrbitPoint_eq_flag {m : ℕ}
    (S : Fin m → Finset (Fin N)) (hS : Monotone S)
    (W : ∀ l, G((S l)ᶜ.card, A ⊗[R] (Fin N → R); A))
    (hW : ∀ ⦃l l'⦄, l < l' → (W l).toSubmodule ≤ (W l').toSubmodule) :
    ∃ (B : CommAlgCat.{v} R) (φ : A →ₐ[R] B) (g : GL (Fin N) B),
      φ.toRingHom.FaithfullyFlat ∧ φ.toRingHom.FinitePresentation ∧
        ∀ l, grassmannianOrbitPoint R (S l) g = map φ (W l) := by
  -- lift the steps `l < k` by induction on `k`
  suffices H : ∀ k ≤ m, ∃ (B : CommAlgCat.{v} R) (φ : A →ₐ[R] B) (g : GL (Fin N) B),
      φ.toRingHom.FaithfullyFlat ∧ φ.toRingHom.FinitePresentation ∧
        ∀ l : Fin m, l.val < k → grassmannianOrbitPoint R (S l) g = map φ (W l) by
    obtain ⟨B, φ, g, hflat, hfp, hg⟩ := H m le_rfl
    exact ⟨B, φ, g, hflat, hfp, fun l ↦ hg l l.isLt⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨CommAlgCat.of R A, AlgHom.id R A, 1,
      RingHom.FaithfullyFlat.of_bijective Function.bijective_id, RingHom.FinitePresentation.id A,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨B, φ, g, hflat, hfp, hg⟩ := ih (Nat.le_of_succ_le hk)
    let l₀ : Fin m := ⟨k, hk⟩
    -- the coordinates of the steps already lifted
    let U := (Finset.univ.filter fun l : Fin m ↦ l.val < k).sup S
    have hUS : U ⊆ S l₀ := Finset.sup_le fun l hl ↦
      hS (Fin.le_def.mpr (Finset.mem_filter.mp hl).2.le)
    have hU : ∀ j ∈ U, (TensorProduct.piScalarRight R B B (Fin N)).symm
        ((↑g : Matrix (Fin N) (Fin N) B) *ᵥ Pi.single j 1) ∈ (map φ (W l₀)).toSubmodule := by
      intro j hj
      obtain ⟨l, hl, hjl⟩ := Finset.mem_sup.mp hj
      have hl := (Finset.mem_filter.mp hl).2
      have hmem := piScalarRight_symm_mulVec_single_mem_grassmannianOrbitPoint (R := R) g hjl
      rw [hg l hl] at hmem
      exact map_toSubmodule_mono φ (hW (Fin.lt_def.mpr hl)) hmem
    obtain ⟨B', φ', h, hflat', hfp', hh, hhU⟩ :=
      exists_faithfullyFlat_grassmannianOrbitPoint_mul_eq R (S l₀) hUS g (map φ (W l₀)) hU
    refine ⟨B', φ'.comp φ, GeneralLinearGroup.map (φ' : B →+* B') g * h,
      hflat.comp hflat', hfp'.comp hfp, fun l hl ↦ ?_⟩
    rw [Grassmannian.map_comp]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
    · have hSU : S l ⊆ U := Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
      rw [grassmannianOrbitPoint_mul_of_forall_mulVec_single _ _ fun j hj ↦ hhU j (hSU hj),
        ← map_grassmannianOrbitPoint, hg l hl]
    · obtain rfl : l = l₀ := Fin.ext hl
      exact hh

end Lift

section Quotient

open Opposite AlgebraicGeometry

variable (R : Type u) [CommRing R] {N m : ℕ} (S : Fin m → Finset (Fin N)) (hS : Monotone S)

variable {R S} in
/-- The orbit flag `(g · F_(S_l))_l` of a point `g` of `GL_N` with values in `A`, as an `A`-valued
point of the flag scheme over `Spec R`. -/
private noncomputable def flagOrbitHom {A : CommAlgCat.{u} R}
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    (algSpec (.of R)).obj (op A) ⟶
      TauCeti.AlgebraicGeometry.flagScheme R (Fin N → R) fun l ↦ (S l)ᶜ.card :=
  TauCeti.AlgebraicGeometry.flagSchemeHomEquiv.symm
    ⟨fun l ↦ grassmannianOrbitPoint R (S l) (pointsMulEquiv N g),
      fun _ _ hll' ↦ grassmannianOrbitPoint_mono (hS hll'.le) _⟩

variable {R S hS} in
private theorem flagSchemeHomEquiv_flagOrbitHom {A : CommAlgCat.{u} R}
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) (l : Fin m) :
    (TauCeti.AlgebraicGeometry.flagSchemeHomEquiv (flagOrbitHom hS g)).val l =
      grassmannianOrbitPoint R (S l) (pointsMulEquiv N g) := by
  rw [flagOrbitHom, Equiv.apply_symm_apply]

variable {R S hS} in
private theorem flagOrbitHom_mapValue {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    flagOrbitHom hS (AlgHom.mapValue (H := coordinateHopfAlgebra R N) φ.hom g) =
      (algSpec (.of R)).map φ.op ≫ flagOrbitHom hS g := by
  refine TauCeti.AlgebraicGeometry.flagSchemeHomEquiv.injective (Subtype.ext (funext fun l ↦ ?_))
  rw [flagSchemeHomEquiv_flagOrbitHom]
  refine Eq.trans ?_ (TauCeti.AlgebraicGeometry.flagSchemeHomEquiv_apply_of_comp φ.hom
    (flagOrbitHom hS g) ((algSpec (.of R)).map φ.op ≫ flagOrbitHom hS g) ?_ l).symm
  · rw [flagSchemeHomEquiv_flagOrbitHom, pointsMulEquiv_mapValue, map_grassmannianOrbitPoint]
  · -- `φ` is `CommAlgCat.ofHom φ.hom` up to eta, the form `algSpec_map_left_ofAlgHom` rewrites
    change _ = ((algSpec (.of R)).map (CommAlgCat.ofHom φ.hom).op).left ≫ _
    rw [algSpec_map_left_ofAlgHom]
    rfl

variable {R S hS} in
private theorem flagOrbitHom_eq_iff_forall {A : CommAlgCat.{u} R}
    (g g' : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    flagOrbitHom hS g = flagOrbitHom hS g' ↔
      ∀ l, grassmannianOrbitPoint R (S l) (pointsMulEquiv N g) =
        grassmannianOrbitPoint R (S l) (pointsMulEquiv N g') := by
  refine ⟨fun h l ↦ ?_, fun h ↦ ?_⟩
  · rw [← flagSchemeHomEquiv_flagOrbitHom (hS := hS), ← flagSchemeHomEquiv_flagOrbitHom (hS := hS),
      h]
  · unfold flagOrbitHom
    congr 1
    exact Subtype.ext (funext h)

variable {R S} in
private theorem flagOrbitHom_eq_iff {α : Type*} [LinearOrder α] {w : Fin N → α}
    (hw : ∀ i j, w i < w j ↔ ∃ l, i ∉ S l ∧ j ∈ S l) {A : CommAlgCat.{u} R}
    (g g' : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    flagOrbitHom hS g = flagOrbitHom hS g' ↔
      g⁻¹ * g' ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) A := by
  refine Iff.trans ?_
    (mem_weightParabolicDefiningPointsSubgroup_iff_blockTriangular R w (A := A) (g⁻¹ * g')).symm
  rw [map_mul, map_inv, flagOrbitHom_eq_iff_forall]
  simp only [grassmannianOrbitPoint_eq_iff]
  constructor
  · intro h i j hij
    obtain ⟨l, hi, hj⟩ := (hw i j).mp (OrderDual.toDual_lt_toDual.mp hij)
    exact h l i hi j hj
  · intro h l i hi j hj
    exact h (OrderDual.toDual_lt_toDual.mpr ((hw i j).mpr ⟨l, hi, hj⟩))

/-- **The orbit map of a coordinate flag on functors of points.** A point `g` of `GL_N` with values
in an `R`-algebra `A` is sent to the point `(g · F_(S_l))_l` of the flag scheme of quotient ranks
`#(S_l)ᶜ` of `Rᴺ`. -/
noncomputable def flagOrbitPoints :
    HopfAlgebra.pointsPresheaf (coordinateHopfAlgebra R N) ⋙ uliftFunctor.{u + 1, u} ⟶
      (CommAlgCat.pointsSheaf
        (TauCeti.AlgebraicGeometry.flagScheme R (Fin N → R) fun l ↦ (S l)ᶜ.card)).obj where
  app A := ↾fun g ↦ ULift.up (flagOrbitHom hS g.down)
  naturality A B χ := by
    ext ⟨g⟩
    exact congrArg ULift.up (flagOrbitHom_mapValue χ.unop.unop g)

/-- The orbit map of a coordinate flag sends a point `g` of `GL_N` to the flag `(g · F_(S_l))_l`. -/
theorem flagSchemeHomEquiv_flagOrbitPoints_app (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A.unop.unop) (l : Fin m) :
    (TauCeti.AlgebraicGeometry.flagSchemeHomEquiv
        ((flagOrbitPoints R S hS).app A (ULift.up g)).down).val l =
      grassmannianOrbitPoint R (S l) (pointsMulEquiv N g) :=
  flagSchemeHomEquiv_flagOrbitHom (hS := hS) g l

/-- **The orbit map is an fppf epimorphism.** Every flag of the given ranks lifts to `GL_N` after a
faithfully flat, finitely presented extension of its value algebra
(`exists_faithfullyFlat_grassmannianOrbitPoint_eq_flag`). -/
instance isLocallySurjective_flagOrbitPoints :
    Presheaf.IsLocallySurjective (CommAlgCat.fppfTopology R) (flagOrbitPoints R S hS) where
  imageSieve_mem {U} y := by
    obtain ⟨y⟩ := y
    set W := TauCeti.AlgebraicGeometry.flagSchemeHomEquiv y
    obtain ⟨B, φ, g, hflat, hfp, hg⟩ :=
      exists_faithfullyFlat_grassmannianOrbitPoint_eq_flag R S hS W.val W.property
    refine GrothendieckTopology.superset_covering _ ?_
      (CommAlgCat.generate_singleton_op_mem_fppfTopology (CommAlgCat.ofHom φ) hflat hfp)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    refine ⟨ULift.up ((pointsMulEquiv N).symm g), congrArg ULift.up ?_⟩
    refine TauCeti.AlgebraicGeometry.flagSchemeHomEquiv.injective
      (Subtype.ext (funext fun l ↦ ?_))
    -- unfold the orbit map and the restriction of points of the sheaf (`pointsSheaf_obj_map`)
    change (TauCeti.AlgebraicGeometry.flagSchemeHomEquiv
        (flagOrbitHom hS ((pointsMulEquiv N).symm g))).val l =
      (TauCeti.AlgebraicGeometry.flagSchemeHomEquiv
        ((algSpec (.of R)).map (CommAlgCat.ofHom φ).op ≫ y)).val l
    rw [flagSchemeHomEquiv_flagOrbitHom, MulEquiv.apply_symm_apply, hg,
      TauCeti.AlgebraicGeometry.flagSchemeHomEquiv_apply_of_comp φ y _ ?_ l]
    -- the restriction along `φ` is the composite with `(algSpec R).map (ofHom φ).op`, whose
    -- underlying morphism `algSpec_map_left_ofAlgHom` computes
    change _ = ((algSpec (.of R)).map (CommAlgCat.ofHom φ).op).left ≫ y.left
    rw [algSpec_map_left_ofAlgHom]
    -- the coercion of `φ` to a ring map, which `algSpec_map_left_ofAlgHom` produces
    rfl

variable {α : Type*} [LinearOrder α] (w : Fin N → α)
  (hw : ∀ i j, w i < w j ↔ ∃ l, i ∉ S l ∧ j ∈ S l)

/-- The orbit map of a coordinate flag, descended to the fppf homogeneous quotient `GL_N / P_w` by
the weight parabolic of a weight `w` cutting out the stabilizer of the flag. -/
noncomputable def fppfHomogeneousQuotientToFlagScheme :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) ⟶
      CommAlgCat.pointsSheaf
        (TauCeti.AlgebraicGeometry.flagScheme R (Fin N → R) fun l ↦ (S l)ᶜ.card) :=
  (CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv _ _ _).symm
    ⟨flagOrbitPoints R S hS, fun _ g n ↦ congrArg ULift.up
      ((flagOrbitHom_eq_iff hS hw _ _).mpr (by simp))⟩

/-- The descended orbit map restricts to the orbit map along the quotient projection. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientToFlagScheme :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) ≫
      (fppfHomogeneousQuotientToFlagScheme R S hS w hw).hom = flagOrbitPoints R S hS :=
  CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv_symm_apply _ _ _ _ _

instance isIso_fppfHomogeneousQuotientToFlagScheme :
    IsIso (fppfHomogeneousQuotientToFlagScheme R S hS w hw) :=
  CommHopfAlgCat.isIso_fppfHomogeneousQuotientHomEquiv_symm _ _ _ _ _ fun _ g g' h ↦
    (flagOrbitHom_eq_iff hS hw g g').mp (congrArg ULift.down h)

/-- **`GL_N / P` is a flag scheme.** Over every commutative ring `R`, let `S₀ ⊆ ⋯ ⊆ S_(m-1)` be an
increasing family of sets of coordinates and `w` a weight whose weight parabolic `P_w` is the
stabilizer of the flag of coordinate subspaces `F_(S_l)` spanned by the `eᵢ` with `i ∈ S_l`, that
is, `w i < w j` exactly when some `S_l` contains `j` but not `i`. Then
`g ↦ (g · F_(S_l))_l` identifies the fppf homogeneous quotient `GL_N / P_w` with the sheaf of
points of the flag scheme of quotient ranks `#(S_l)ᶜ` of `Rᴺ`. -/
noncomputable def fppfHomogeneousQuotientIsoFlagScheme :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) ≅
      CommAlgCat.pointsSheaf
        (TauCeti.AlgebraicGeometry.flagScheme R (Fin N → R) fun l ↦ (S l)ᶜ.card) :=
  asIso (fppfHomogeneousQuotientToFlagScheme R S hS w hw)

@[simp]
theorem fppfHomogeneousQuotientIsoFlagScheme_hom :
    (fppfHomogeneousQuotientIsoFlagScheme R S hS w hw).hom =
      fppfHomogeneousQuotientToFlagScheme R S hS w hw :=
  (rfl)

variable {n : ℕ} in
/-- **`GL_(n+1)/P_J` is a partial flag scheme.** List the indices `a ∉ J` in increasing order as
`a₀ < a₁ < ⋯`. The standard parabolic `P_J` is the stabilizer of the standard partial flag with
steps spanned by `e₀, …, e_(a_l)`, so `GL_(n+1)/P_J` is the scheme of flags of `R^(n+1)` with
quotient ranks `n - a_l`, that is, with steps of ranks `a_l + 1`. The empty label gives the full
flag scheme `GL_(n+1)/B`, and the full label gives the point. -/
noncomputable def fppfHomogeneousQuotientStandardWeightIsoFlagScheme (J : Finset (Fin n)) :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R (standardWeight J)) ≅
      CommAlgCat.pointsSheaf (TauCeti.AlgebraicGeometry.flagScheme R (Fin (n + 1) → R)
        fun l : Fin Jᶜ.card ↦ (Finset.Iic (Jᶜ.orderEmbOfFin rfl l).castSucc)ᶜ.card) :=
  fppfHomogeneousQuotientIsoFlagScheme R _
    (fun _ _ h ↦ Finset.Iic_subset_Iic.mpr
      (Fin.castSucc_le_castSucc_iff.mpr ((Jᶜ.orderEmbOfFin rfl).monotone h)))
    _ (standardWeight_lt_iff_exists_orderEmbOfFin J)

variable {n : ℕ} in
/-- The standard partial flag isomorphism is the orbit isomorphism for the coordinate
flag with steps indexed by the complement of `J`. -/
theorem fppfHomogeneousQuotientStandardWeightIsoFlagScheme_def (J : Finset (Fin n)) :
    fppfHomogeneousQuotientStandardWeightIsoFlagScheme R J =
      fppfHomogeneousQuotientIsoFlagScheme R _
        (fun _ _ h ↦ Finset.Iic_subset_Iic.mpr
          (Fin.castSucc_le_castSucc_iff.mpr ((Jᶜ.orderEmbOfFin rfl).monotone h)))
        _ (standardWeight_lt_iff_exists_orderEmbOfFin J) :=
  (rfl)

variable {n : ℕ} in
@[simp]
theorem fppfHomogeneousQuotientStandardWeightIsoFlagScheme_hom (J : Finset (Fin n)) :
    (fppfHomogeneousQuotientStandardWeightIsoFlagScheme R J).hom =
      fppfHomogeneousQuotientToFlagScheme R _
        (fun _ _ h ↦ Finset.Iic_subset_Iic.mpr
          (Fin.castSucc_le_castSucc_iff.mpr ((Jᶜ.orderEmbOfFin rfl).monotone h)))
        _ (standardWeight_lt_iff_exists_orderEmbOfFin J) :=
  (rfl)

variable (n : ℕ) in
/-- **`GL_(n+1)/B` is the full flag scheme.** The standard parabolic of the empty label, the
upper-triangular subgroup `B`, is the stabilizer of the standard full flag with steps spanned by
`e₀, …, e_l`. So `GL_(n+1)/B` is the scheme of full flags of `R^(n+1)`, with quotient ranks
`n - l`, that is, with steps of ranks `l + 1`. -/
noncomputable def fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R (standardWeight (∅ : Finset (Fin n)))) ≅
      CommAlgCat.pointsSheaf (TauCeti.AlgebraicGeometry.flagScheme R (Fin (n + 1) → R)
        fun l : Fin n ↦ n - l) :=
  fppfHomogeneousQuotientIsoFlagScheme R (fun l : Fin n ↦ Finset.Iic l.castSucc)
      (fun _ _ h ↦ Finset.Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr h)) _
      standardWeight_empty_lt_iff_exists_mem_Iic ≪≫
    eqToIso (congrArg (fun q ↦ CommAlgCat.pointsSheaf
        (TauCeti.AlgebraicGeometry.flagScheme R (Fin (n + 1) → R) q))
      (funext fun l ↦ by simp [Finset.card_compl, Fin.card_Iic]))

variable (n : ℕ) in
/-- The full flag isomorphism is the coordinate flag isomorphism with quotient ranks
identified with `n - l` at each step `l`. -/
theorem fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme_def :
    fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme R n =
      fppfHomogeneousQuotientIsoFlagScheme R (fun l : Fin n ↦ Finset.Iic l.castSucc)
          (fun _ _ h ↦ Finset.Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr h)) _
          standardWeight_empty_lt_iff_exists_mem_Iic ≪≫
        eqToIso (congrArg (fun q ↦ CommAlgCat.pointsSheaf
            (TauCeti.AlgebraicGeometry.flagScheme R (Fin (n + 1) → R) q))
          (funext fun l ↦ by simp [Finset.card_compl, Fin.card_Iic])) :=
  (rfl)

variable (n : ℕ) in
/-- The isomorphism `GL_(n+1)/B ≅ Fl(R^(n+1))` is the orbit map of the standard full flag,
followed by the identification of its quotient ranks `#(Iic l)ᶜ` with `n - l`. -/
@[simp]
theorem fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme_hom :
    (fppfHomogeneousQuotientStandardWeightEmptyIsoFlagScheme R n).hom =
      fppfHomogeneousQuotientToFlagScheme R (fun l : Fin n ↦ Finset.Iic l.castSucc)
          (fun _ _ h ↦ Finset.Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr h)) _
          standardWeight_empty_lt_iff_exists_mem_Iic ≫
        eqToHom (congrArg (fun q ↦ CommAlgCat.pointsSheaf
            (TauCeti.AlgebraicGeometry.flagScheme R (Fin (n + 1) → R) q))
          (funext fun l ↦ by simp [Finset.card_compl, Fin.card_Iic])) :=
  (rfl)

end Quotient

end TauCeti.GeneralLinear
