/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Functor
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic
public import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Automatic contractivity and isometricity of linear dagger functors

A complex linear dagger-preserving functor `F` between C*-categories restricts, on each object
`X`, to a unital star algebra homomorphism `F.mapEndStarAlgHom ℂ X : End X →⋆ₐ[ℂ] End (F.obj X)`
of C*-algebras. Such homomorphisms are contractive, monotone in the spectral order, and isometric
(and order-reflecting) when injective. The C*-identity `‖f‖² = ‖f†f‖` transfers these facts to
arrows between different objects:

* Every complex linear dagger functor is contractive on Hom spaces (`Functor.norm_map_le`),
  bundling to a `1`-Lipschitz continuous linear map `Functor.mapCLM` with norm-closed kernel
  morphism ideal `Functor.isClosed_kerIdeal`.
* A faithful complex linear dagger functor is isometric on Hom spaces (`Functor.norm_map`),
  bundling to `Functor.mapLinearIsometry` (and `Functor.mapLinearIsometryEquiv` when full), and
  preserves and reflects the spectral order on `End X`. Conversely, norm preservation on all
  arrows characterizes faithfulness (`Functor.faithful_iff_forall_norm_map_eq`).
* An arrow `g : A ⟶ F.obj Z` compresses endomorphisms of `Z` to endomorphisms of `A` by the
  positive linear map `Functor.compression`, `a ↦ g ≫ F.map a ≫ dagger g`, which is bounded by
  `‖g‖ ^ 2`. When `g ≫ F.map k = 0` only for `k = 0`, it is faithful on positive endomorphisms
  (`Functor.compression_eq_zero_iff`), hence strictly positive on nonzero ones
  (`Functor.compression_pos`).

As in `TauCeti.Analysis.CStarAlgebra.Category.Hom.Space`, topological and continuous-linear-map
statements use the canonical norm-induced structures `CStarCategory.normedAddCommGroup` and
`CStarCategory.normedSpace`, activated locally so no global instances leak to downstream modules.

## References

* P. Ghez, R. Lima, J. E. Roberts, *W\*-categories*, Pacific J. Math. 120 (1985), 79–109.
* P. D. Mitchener, *C\*-categories*, Proc. London Math. Soc. (3) 84 (2002), 375–404.
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

attribute [local instance] CStarCategory.normedAddCommGroup CStarCategory.normedSpace

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear ℂ D]
  [DaggerCategory D] [DaggerPreadditive D] [DaggerLinear ℂ D]
  [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
variable (F : C ⥤ D) [F.Additive] [F.Linear ℂ] [F.PreservesDagger]

/-! ### Automatic contractivity, Hom-space CLM, and closed kernel ideal -/

omit [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] in
/-- The square of the norm of `F.map f` is the norm of `F.map (f ≫ dagger f)`. -/
private theorem sq_norm_map {X Y : C} (f : X ⟶ Y) :
    ‖F.map f‖ ^ 2 = ‖F.mapEndStarAlgHom ℂ X (.of (f ≫ dagger f))‖ := by
  rw [End.norm_def, mapEndStarAlgHom_asHom, F.map_comp, F.map_dagger,
    CStarCategory.norm_self_comp_dagger]

/-- A complex linear dagger functor between C*-categories is contractive on Hom spaces. -/
theorem norm_map_le {X Y : C} (f : X ⟶ Y) : ‖F.map f‖ ≤ ‖f‖ := by
  refine (pow_le_pow_iff_left₀ (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg f)
    two_ne_zero).1 ?_
  rw [sq_norm_map, ← CStarCategory.norm_self_comp_dagger, ← End.norm_of]
  exact NonUnitalStarAlgHom.norm_apply_le _ _

/-- Nonnegative-norm version of `CategoryTheory.Functor.norm_map_le`. -/
theorem nnNorm_map_le {X Y : C} (f : X ⟶ Y) : ‖F.map f‖₊ ≤ ‖f‖₊ :=
  F.norm_map_le f

/-- The action of a `ℂ`-linear dagger functor on Hom spaces bundled as a continuous linear map. -/
def mapCLM (X Y : C) : (X ⟶ Y) →L[ℂ] (F.obj X ⟶ F.obj Y) :=
  (F.mapLinearMap ℂ).mkContinuous 1 fun f => by
    simpa using F.norm_map_le f

/-- Evaluation of `F.mapCLM` applies `F.map`. -/
@[simp] theorem mapCLM_apply (X Y : C) (f : X ⟶ Y) :
    F.mapCLM X Y f = F.map f := (rfl)

/-- Forgetting continuity from `F.mapCLM` recovers `F.mapLinearMap ℂ`. -/
@[simp] theorem mapCLM_toLinearMap (X Y : C) :
    (F.mapCLM X Y).toLinearMap = F.mapLinearMap ℂ := (rfl)

/-- The operator norm of `F.mapCLM X Y` is at most `1`. -/
theorem norm_mapCLM_le (X Y : C) : ‖F.mapCLM X Y‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `F.map` is `1`-Lipschitz on every Hom space (with its norm-induced metric). -/
theorem lipschitzWith_map (X Y : C) :
    LipschitzWith 1 (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  rw [← funext (F.mapCLM_apply X Y)]
  exact ContinuousLinearMap.lipschitzWith_of_opNorm_le (F.norm_mapCLM_le X Y)

/-- `F.map` is continuous on every Hom space (with its norm-induced topology). -/
@[fun_prop] theorem continuous_map (X Y : C) :
    Continuous (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  (F.mapCLM X Y).continuous

/-- Each Hom-space component of the kernel morphism ideal `F.kerIdeal` of a `ℂ`-linear dagger
functor between C*-categories is norm-closed. -/
theorem isClosed_kerIdeal (X Y : C) :
    IsClosed (F.kerIdeal.hom X Y : Set (X ⟶ Y)) := by
  convert (F.mapCLM X Y).isClosed_ker
  ext f
  simp [Functor.mem_kerIdeal_hom, LinearMap.mem_ker]

/-! ### Faithful and fully faithful linear dagger functors -/

/-- A faithful complex linear dagger functor between C*-categories is isometric on Hom
spaces. -/
@[simp] theorem norm_map [F.Faithful] {X Y : C} (f : X ⟶ Y) : ‖F.map f‖ = ‖f‖ := by
  refine (pow_left_inj₀ (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg f)
    two_ne_zero).1 ?_
  have hinj := (F.mapEndAlgHom_injective_iff ℂ X).2 F.map_injective
  rw [← toAlgHom_mapEndStarAlgHom, StarAlgHom.coe_toAlgHom] at hinj
  rw [sq_norm_map, ← CStarCategory.norm_self_comp_dagger, ← End.norm_of]
  exact NonUnitalStarAlgHom.norm_map _ hinj _

/-- Nonnegative-norm version of `CategoryTheory.Functor.norm_map`. -/
@[simp] theorem nnNorm_map [F.Faithful] {X Y : C} (f : X ⟶ Y) : ‖F.map f‖₊ = ‖f‖₊ :=
  NNReal.eq (F.norm_map f)

/-- The Hom-space action of a faithful `ℂ`-linear dagger functor bundled as a `ℂ`-linear
isometry. -/
def mapLinearIsometry [F.Faithful] (X Y : C) :
    (X ⟶ Y) →ₗᵢ[ℂ] (F.obj X ⟶ F.obj Y) where
  toLinearMap := F.mapLinearMap ℂ
  norm_map' := F.norm_map

/-- Evaluation of `F.mapLinearIsometry` applies `F.map`. -/
@[simp] theorem mapLinearIsometry_apply [F.Faithful] (X Y : C) (f : X ⟶ Y) :
    F.mapLinearIsometry X Y f = F.map f := (rfl)

/-- Forgetting isometricity from `F.mapLinearIsometry` recovers `F.mapCLM`. -/
@[simp] theorem mapLinearIsometry_toContinuousLinearMap [F.Faithful] (X Y : C) :
    (F.mapLinearIsometry X Y).toContinuousLinearMap = F.mapCLM X Y := by
  ext f; rfl

/-- Forgetting continuity from `F.mapLinearIsometry` recovers `F.mapLinearMap ℂ`. -/
@[simp] theorem mapLinearIsometry_toLinearMap [F.Faithful] (X Y : C) :
    (F.mapLinearIsometry X Y).toLinearMap = F.mapLinearMap ℂ := (rfl)

/-- A faithful `ℂ`-linear dagger functor induces an isometry on every Hom space. -/
theorem isometry_map [F.Faithful] (X Y : C) :
    Isometry (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  (F.mapLinearIsometry X Y).isometry

/-- A `ℂ`-linear dagger functor between C*-categories is faithful if and only if it preserves the
norm of every morphism. -/
theorem faithful_iff_forall_norm_map_eq :
    F.Faithful ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ‖F.map f‖ = ‖f‖ :=
  ⟨fun _ _ _ f => F.norm_map f, fun h =>
    ⟨fun {X Y} _ _ hfg =>
      (AddMonoidHomClass.isometry_of_norm (F.mapLinearMap ℂ (X := X) (Y := Y))
        (fun f => h f)).injective hfg⟩⟩

/-- A faithful `ℂ`-linear dagger functor reflects and preserves the spectral order on `End X`. -/
@[simp] theorem mapEndStarAlgHom_le_iff [F.Faithful] (X : C) {a b : End X} :
    F.mapEndStarAlgHom ℂ X a ≤ F.mapEndStarAlgHom ℂ X b ↔ a ≤ b := by
  have hinj := (F.mapEndAlgHom_injective_iff ℂ X).2 F.map_injective
  rw [← toAlgHom_mapEndStarAlgHom, StarAlgHom.coe_toAlgHom] at hinj
  exact NonUnitalStarAlgHom.map_le_map_iff (F.mapEndStarAlgHom ℂ X) hinj

/-- A faithful `ℂ`-linear dagger functor reflects and preserves positivity in `End X`. -/
@[simp] theorem mapEndStarAlgHom_nonneg_iff [F.Faithful] (X : C) {a : End X} :
    0 ≤ F.mapEndStarAlgHom ℂ X a ↔ 0 ≤ a := by
  simpa only [map_zero] using F.mapEndStarAlgHom_le_iff X (a := 0) (b := a)

/-- The Hom-space action of a fully faithful `ℂ`-linear dagger functor bundled as a `ℂ`-linear
isometric equivalence. -/
def mapLinearIsometryEquiv [F.Full] [F.Faithful] (X Y : C) :
    (X ⟶ Y) ≃ₗᵢ[ℂ] (F.obj X ⟶ F.obj Y) where
  __ := F.homLinearEquiv ℂ X Y
  norm_map' f := by simp

/-- Forward evaluation of `F.mapLinearIsometryEquiv` applies `F.map`. -/
@[simp] theorem mapLinearIsometryEquiv_apply [F.Full] [F.Faithful] (X Y : C) (f : X ⟶ Y) :
    F.mapLinearIsometryEquiv X Y f = F.map f := by
  simp [mapLinearIsometryEquiv]

/-- Inverse evaluation of `F.mapLinearIsometryEquiv` applies `F.preimage`. -/
@[simp] theorem mapLinearIsometryEquiv_symm_apply [F.Full] [F.Faithful] (X Y : C)
    (g : F.obj X ⟶ F.obj Y) :
    (F.mapLinearIsometryEquiv X Y).symm g = F.preimage g :=
  F.homLinearEquiv_symm_apply ℂ g

/-- Taking `F.preimage` along a fully faithful `ℂ`-linear dagger functor preserves norms. -/
@[simp] theorem norm_preimage [F.Full] [F.Faithful] {X Y : C} (g : F.obj X ⟶ F.obj Y) :
    ‖F.preimage g‖ = ‖g‖ := by
  simpa only [mapLinearIsometryEquiv_symm_apply] using
    (F.mapLinearIsometryEquiv X Y).symm.norm_map g

/-- Forgetting invertibility from `F.mapLinearIsometryEquiv` recovers `F.mapLinearIsometry`. -/
@[simp] theorem mapLinearIsometryEquiv_toLinearIsometry [F.Full] [F.Faithful] (X Y : C) :
    (F.mapLinearIsometryEquiv X Y).toLinearIsometry = F.mapLinearIsometry X Y := by
  ext f; simp

/-- Forgetting the norm from `F.mapLinearIsometryEquiv` recovers `F.homLinearEquiv ℂ`. -/
@[simp] theorem mapLinearIsometryEquiv_toLinearEquiv [F.Full] [F.Faithful] (X Y : C) :
    (F.mapLinearIsometryEquiv X Y).toLinearEquiv = F.homLinearEquiv ℂ X Y := (rfl)

/-! ### Compression along a dagger functor -/

section Compression

variable {Z : C} {A : D}

/-- For a linear dagger functor `F` between C*-categories and an arrow `g : A ⟶ F.obj Z`, the
positive linear map `End Z → End A` sending `a` to `g ≫ F.map a ≫ dagger g`. -/
def compression (g : A ⟶ F.obj Z) : End Z →ₚ[ℂ] End A :=
  .mk₀
    { toFun a := End.of (g ≫ F.map a.asHom ≫ dagger g)
      map_add' a b := by ext; simp
      map_smul' c a := by ext; simp }
    fun a ha => by
      obtain ⟨W, f, rfl⟩ := End.nonneg_iff.1 ha
      simpa using End.self_comp_dagger_nonneg (g ≫ F.map f)

variable (g : A ⟶ F.obj Z)

/-- The defining formula of the compression. -/
@[simp] theorem compression_asHom (a : End Z) :
    (F.compression g a).asHom = g ≫ F.map a.asHom ≫ dagger g := (rfl)

/-- The compression of the identity is `g ≫ dagger g`. -/
@[simp] theorem compression_one : F.compression g 1 = End.of (g ≫ dagger g) := by
  ext; simp

/-- The compression of the identity has norm `‖g‖ ^ 2`. -/
theorem norm_compression_one : ‖F.compression g 1‖ = ‖g‖ ^ 2 := by
  rw [compression_one, End.norm_of, CStarCategory.norm_self_comp_dagger]

/-- The compression along `g` is bounded by `‖g‖ ^ 2`. -/
theorem norm_compression_apply_le (a : End Z) : ‖F.compression g a‖ ≤ ‖g‖ ^ 2 * ‖a‖ := by
  rw [End.norm_def, End.norm_def, compression_asHom]
  calc ‖g ≫ F.map a.asHom ≫ dagger g‖ ≤ ‖g‖ * (‖F.map a.asHom‖ * ‖dagger g‖) :=
        (CStarCategory.norm_comp_le _ _).trans <|
          mul_le_mul_of_nonneg_left (CStarCategory.norm_comp_le _ _) (CStarCategory.norm_nonneg _)
    _ ≤ ‖g‖ * (‖a.asHom‖ * ‖g‖) := by
        rw [CStarCategory.norm_dagger]
        have := CStarCategory.norm_nonneg g
        gcongr
        exact F.norm_map_le _
    _ = ‖g‖ ^ 2 * ‖a.asHom‖ := by ring

variable {F g}

/-- The compression along `g` is faithful on positive endomorphisms when `g ≫ F.map k = 0` only
for `k = 0`. -/
theorem compression_eq_zero_iff
    (hg : ∀ {W : C} (k : Z ⟶ W), g ≫ F.map k = 0 → k = 0) {a : End Z} (ha : 0 ≤ a) :
    F.compression g a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  obtain ⟨W, f, rfl⟩ := End.nonneg_iff.1 ha
  have h0 : (g ≫ F.map f) ≫ dagger (g ≫ F.map f) = 0 := by
    simpa using congrArg End.asHom h
  rw [hg f (CStarCategory.self_comp_dagger_eq_zero.1 h0)]
  ext; simp

/-- The compression along `g` is strictly positive on nonzero positive endomorphisms when
`g ≫ F.map k = 0` only for `k = 0`. -/
theorem compression_pos (hg : ∀ {W : C} (k : Z ⟶ W), g ≫ F.map k = 0 → k = 0) {a : End Z}
    (ha : 0 < a) : 0 < F.compression g a :=
  (map_nonneg _ ha.le).lt_of_ne' (mt (compression_eq_zero_iff hg ha.le).1 ha.ne')

/-- The compression along `g` of the identity of a nonzero object is strictly positive when
`g ≫ F.map k = 0` only for `k = 0`. -/
theorem compression_one_pos (hg : ∀ {W : C} (k : Z ⟶ W), g ≫ F.map k = 0 → k = 0)
    (hZ : ¬Limits.IsZero Z) : 0 < F.compression g 1 :=
  compression_pos hg <| zero_le_one.lt_of_ne' fun h =>
    hZ <| (Limits.IsZero.iff_id_eq_zero Z).2 <| congrArg End.asHom h

end Compression

end CategoryTheory.Functor
