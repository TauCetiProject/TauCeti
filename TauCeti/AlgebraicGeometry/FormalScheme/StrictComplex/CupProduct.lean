/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.Pullback
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.Tensor
import TauCeti.Algebra.Homology.Monoidal.Tensor.Map
import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.QuasiIso

/-!
# The cup product on the Gillet–Soulé groups of a formal scheme

Let `X` be a formal scheme and let `Y = V(𝒥)` and `Z = V(𝒦)` be closed formal subschemes. The
tensor product of complexes induces the cup product of Gillet and Soulé

`K₀^Y(X) × K₀^Z(X) → K₀^{Y ∩ Z}(X)`, `[E] ∪ [F] = [E ⊗ F]`, where `Y ∩ Z = V(𝒥 ⊔ 𝒦)`.

It is well defined because strict complexes are K-flat complexes with flat terms, so that tensoring
with one of them preserves short exact sequences and quasi-isomorphisms. The product is derived:
the homology of `E ⊗ F` is not the tensor product of the homologies of `E` and `F`. For example, the
class of the complex `a : 𝒪_X ⟶ 𝒪_X` has square zero in `K₀^{V(a)}(X)`, for every function `a`
(`TauCeti.FormalScheme.IdealSheafData.strictK0Cup_of_double_self_eq_zero`).

The product `TauCeti.FormalScheme.IdealSheafData.strictK0Cup` is defined with values in `K₀^W(X)`
for any closed formal subscheme `W = V(ℒ)` containing `Y ∩ Z`, that is, for `ℒ ≤ 𝒥 ⊔ 𝒦`. The
choice `ℒ = 𝒥 ⊔ 𝒦` is the product above. With this freedom the associativity, commutativity and
unit laws need no identifications such as `(Y ∩ Z) ∩ W = Y ∩ (Z ∩ W)`, and the products
`K₀(X) × K₀(X) → K₀(X)` and `K₀(X) × K₀^Y(X) → K₀^Y(X)` are special cases.

## Main definitions

* `strictK0Cup h`: the cup product `K₀^Y(X) →+ K₀^Z(X) →+ K₀^W(X)` for `Y ∩ Z ⊆ W`.
* The commutative ring structure on `K₀(X) = StrictK0 ⊥`, with unit `[𝒪_X]`, and the structure of a
  module over it on `StrictK0 𝒥`.
* `strictK0PullbackRingHom f`: the ring homomorphism `f^* : K₀(X) →+* K₀(X')` of a morphism
  `f : X' ⟶ X` of formal schemes.

## Main results

* `strictK0Cup_comm`, `strictK0Cup_assoc`, `strictK0Cup_one_left`, `strictK0Cup_one_right`:
  commutativity, associativity and the unit.
* `strictK0Enlarge_strictK0Cup`, `strictK0Cup_strictK0Enlarge_left`,
  `strictK0Cup_strictK0Enlarge_right`: compatibility with the enlargement of supports.
* `strictK0Cup_smul_left`, `strictK0Cup_smul_right`, `strictK0Enlarge_smul`: the cup product is
  bilinear, and the enlargement of supports linear, over `K₀(X)`.
* `strictK0Cup_of_double_self_eq_zero`: the class of a two-term complex `φ : E ⟶ E` with support in
  `Y` annihilates `K₀^Z(X)` in `K₀^W(X)` if `Z ⊆ W`. The condition `Y ∩ Z ⊆ W` is not enough.
* `strictK0Pullback_strictK0Cup`, `strictK0Pullback_smul`: inverse image along any morphism of
  formal schemes preserves the cup product, and is semilinear over `f^* : K₀(X) →+* K₀(X')`.

## References

* H. Gillet and C. Soulé, *Intersection theory using Adams operations*, Invent. Math. 90 (1987),
  243–277, Section 1.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w w₁ w₂ w₃ w₄ w₅ u

namespace TauCeti.FormalScheme.IdealSheafData

variable {X : FormalScheme.{u}} {𝒥 𝒦 ℒ 𝒜 ℬ 𝒞 : X.IdealSheafData}

/-! ### The product -/

section Tensor

variable {E : CochainComplex X.Modules ℤ}

/-- Tensoring on the left with a strict complex with support in `V(𝒥)` respects the relations
between strict complexes with support in `V(𝒦)`. -/
theorem preservesRelations_tensorObj_left (hE : 𝒥.strictComplexes E) (h : ℒ ≤ 𝒥 ⊔ 𝒦) :
    QuasiIsoK0.PreservesRelations 𝒦.strictComplexes ℒ.strictComplexes
      ((curriedTensor X.Modules).map₂CochainComplex.obj E) := by
  have := isKFlat_of_strictComplexes hE
  have (p : ℤ) : PreservesLimits (tensorLeft (E.X p)) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree (E.X p)
      ((strictComplexes_iff.mp hE).2.1 p)
  -- countable coproducts are exact because all small coproducts are
  have : AB4OfSize.{0} X.Modules := AB4OfSize_shrink.{0, u} _
  exact .tensorObj_left E fun _ hF ↦ strictComplexes_anti h _ (strictComplexes_sup_tensorObj hE hF)

/-- Tensoring on the right with a strict complex with support in `V(𝒥)` respects the relations
between strict complexes with support in `V(𝒦)`. -/
theorem preservesRelations_tensorObj_right (hE : 𝒥.strictComplexes E) (h : ℒ ≤ 𝒦 ⊔ 𝒥) :
    QuasiIsoK0.PreservesRelations 𝒦.strictComplexes ℒ.strictComplexes
      ((curriedTensor X.Modules).map₂CochainComplex.flip.obj E) :=
  (preservesRelations_tensorObj_left hE (h.trans_eq (sup_comm _ _))).tensorObj_flip

end Tensor

variable [EssentiallySmall.{w₁} 𝒥.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w₂} 𝒦.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w₃} ℒ.strictComplexes.FullSubcategory]

/-- **The cup product** `K₀^Y(X) × K₀^Z(X) → K₀^W(X)`, `[E] ∪ [F] = [E ⊗ F]`, for closed formal
subschemes `Y = V(𝒥)`, `Z = V(𝒦)` and `W = V(ℒ)` with `Y ∩ Z ⊆ W`, that is, `ℒ ≤ 𝒥 ⊔ 𝒦`. -/
noncomputable def strictK0Cup (h : ℒ ≤ 𝒥 ⊔ 𝒦) : StrictK0 𝒥 →+ StrictK0 𝒦 →+ StrictK0 ℒ :=
  QuasiIsoK0.map₂ (curriedTensor X.Modules).map₂CochainComplex
    (fun _ hF ↦ preservesRelations_tensorObj_right hF h)
    (fun _ hE ↦ preservesRelations_tensorObj_left hE h)

@[simp]
theorem strictK0Cup_of_of (h : ℒ ≤ 𝒥 ⊔ 𝒦) (E : 𝒥.strictComplexes.FullSubcategory)
    (F : 𝒦.strictComplexes.FullSubcategory) :
    strictK0Cup h (.of E) (.of F) = .of ⟨tensorObj E.obj F.obj,
      strictComplexes_anti h _ (strictComplexes_sup_tensorObj E.property F.property)⟩ :=
  QuasiIsoK0.map₂_of_of _ _ _ E F

/-- The cup product is commutative. -/
theorem strictK0Cup_comm (h : ℒ ≤ 𝒥 ⊔ 𝒦) (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    strictK0Cup h x y = strictK0Cup (h.trans_eq (sup_comm _ _)) y x := by
  obtain ⟨E, rfl⟩ := QuasiIsoK0.of_surjective x
  obtain ⟨F, rfl⟩ := QuasiIsoK0.of_surjective y
  rw [strictK0Cup_of_of, strictK0Cup_of_of]
  exact QuasiIsoK0.of_congr (tensorBraiding E.obj F.obj) _ _

/-- The cup product is associative, for any choice of the supports in which the products are
taken. -/
theorem strictK0Cup_assoc [EssentiallySmall.{w₄} 𝒜.strictComplexes.FullSubcategory]
    [EssentiallySmall.{w₅} ℬ.strictComplexes.FullSubcategory]
    [EssentiallySmall.{w} 𝒞.strictComplexes.FullSubcategory]
    (h₁₂ : 𝒜 ≤ 𝒥 ⊔ 𝒦) (h₁₂₃ : 𝒞 ≤ 𝒜 ⊔ ℒ) (h₂₃ : ℬ ≤ 𝒦 ⊔ ℒ) (h₁₂₃' : 𝒞 ≤ 𝒥 ⊔ ℬ)
    (x : StrictK0 𝒥) (y : StrictK0 𝒦) (z : StrictK0 ℒ) :
    strictK0Cup h₁₂₃ (strictK0Cup h₁₂ x y) z = strictK0Cup h₁₂₃' x (strictK0Cup h₂₃ y z) := by
  obtain ⟨E, rfl⟩ := QuasiIsoK0.of_surjective x
  obtain ⟨F, rfl⟩ := QuasiIsoK0.of_surjective y
  obtain ⟨G, rfl⟩ := QuasiIsoK0.of_surjective z
  simp only [strictK0Cup_of_of]
  exact QuasiIsoK0.of_congr (HomologicalComplex.associator E.obj F.obj G.obj) _ _

/-! ### Enlargement of supports -/

/-- The cup product with values in a larger support is the enlargement of the cup product. -/
@[simp]
theorem strictK0Enlarge_strictK0Cup [EssentiallySmall.{w₄} 𝒜.strictComplexes.FullSubcategory]
    (h : ℒ ≤ 𝒥 ⊔ 𝒦) (h' : 𝒜 ≤ ℒ) (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    strictK0Enlarge h' (strictK0Cup h x y) = strictK0Cup (h'.trans h) x y := by
  obtain ⟨E, rfl⟩ := QuasiIsoK0.of_surjective x
  obtain ⟨F, rfl⟩ := QuasiIsoK0.of_surjective y
  simp only [strictK0Cup_of_of, strictK0Enlarge_of]

/-- The support of the first factor can be enlarged before or after taking the cup product. -/
@[simp]
theorem strictK0Cup_strictK0Enlarge_left
    [EssentiallySmall.{w₄} 𝒜.strictComplexes.FullSubcategory] (h : ℒ ≤ 𝒜 ⊔ 𝒦) (h' : 𝒜 ≤ 𝒥)
    (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    strictK0Cup h (strictK0Enlarge h' x) y = strictK0Cup (h.trans (sup_le_sup_right h' _)) x y := by
  obtain ⟨E, rfl⟩ := QuasiIsoK0.of_surjective x
  obtain ⟨F, rfl⟩ := QuasiIsoK0.of_surjective y
  simp only [strictK0Cup_of_of, strictK0Enlarge_of]

/-- The support of the second factor can be enlarged before or after taking the cup product. -/
@[simp]
theorem strictK0Cup_strictK0Enlarge_right
    [EssentiallySmall.{w₄} 𝒜.strictComplexes.FullSubcategory] (h : ℒ ≤ 𝒥 ⊔ 𝒜) (h' : 𝒜 ≤ 𝒦)
    (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    strictK0Cup h x (strictK0Enlarge h' y) = strictK0Cup (h.trans (sup_le_sup_left h' _)) x y := by
  rw [strictK0Cup_comm, strictK0Cup_strictK0Enlarge_left, strictK0Cup_comm]

/-! ### The ring `K₀(X)` and its modules -/

section Ring

variable [EssentiallySmall.{w} (⊥ : X.IdealSheafData).strictComplexes.FullSubcategory]

/-- The unit of `K₀(X)` is the class of the structure sheaf. -/
noncomputable instance : One (StrictK0 (⊥ : X.IdealSheafData)) where
  one := .of ⟨_, strictComplexes_tensorUnit⟩

/-- The unit of `K₀(X)` is the class of the structure sheaf, placed in degree zero. -/
theorem strictK0_one_def :
    (1 : StrictK0 (⊥ : X.IdealSheafData)) = .of ⟨_, strictComplexes_tensorUnit⟩ :=
  (rfl)

/-- The class of the structure sheaf is a left unit for the cup product. -/
@[simp]
theorem strictK0Cup_one_left (h : ℒ ≤ ⊥ ⊔ 𝒥) (x : StrictK0 𝒥) :
    strictK0Cup h (1 : StrictK0 (⊥ : X.IdealSheafData)) x =
      strictK0Enlarge (h.trans_eq (bot_sup_eq _)) x := by
  obtain ⟨E, rfl⟩ := QuasiIsoK0.of_surjective x
  rw [strictK0_one_def, strictK0Cup_of_of, strictK0Enlarge_of]
  exact QuasiIsoK0.of_congr (HomologicalComplex.leftUnitor E.obj) _ _

/-- The class of the structure sheaf is a right unit for the cup product. -/
@[simp]
theorem strictK0Cup_one_right (h : ℒ ≤ 𝒥 ⊔ ⊥) (x : StrictK0 𝒥) :
    strictK0Cup h x (1 : StrictK0 (⊥ : X.IdealSheafData)) =
      strictK0Enlarge (h.trans_eq (sup_bot_eq _)) x := by
  rw [strictK0Cup_comm, strictK0Cup_one_left]

/-- **The ring `K₀(X)`** of a formal scheme: the product is the cup product with full supports,
`[E] * [F] = [E ⊗ F]`, and the unit is the class of the structure sheaf. -/
noncomputable instance : CommRing (StrictK0 (⊥ : X.IdealSheafData)) where
  __ := (inferInstance : AddCommGroup (StrictK0 (⊥ : X.IdealSheafData)))
  mul x y := strictK0Cup bot_le x y
  left_distrib x y z := map_add (strictK0Cup bot_le x) y z
  right_distrib x y z := DFunLike.congr_fun (map_add (strictK0Cup bot_le) x y) z
  zero_mul x := DFunLike.congr_fun (map_zero (strictK0Cup bot_le)) x
  mul_zero x := map_zero (strictK0Cup bot_le x)
  mul_assoc := strictK0Cup_assoc _ _ _ _
  one_mul x := (strictK0Cup_one_left bot_le x).trans (by simp)
  mul_one x := (strictK0Cup_one_right bot_le x).trans (by simp)
  mul_comm := strictK0Cup_comm _

/-- The product of `K₀(X)` is the cup product with full supports. -/
theorem strictK0_mul_def (x y : StrictK0 (⊥ : X.IdealSheafData)) :
    x * y = strictK0Cup bot_le x y :=
  (rfl)

@[simp]
theorem strictK0_of_mul_of (E F : (⊥ : X.IdealSheafData).strictComplexes.FullSubcategory) :
    (.of E * .of F : StrictK0 (⊥ : X.IdealSheafData)) = .of ⟨tensorObj E.obj F.obj,
      strictComplexes_anti bot_le _ (strictComplexes_sup_tensorObj E.property F.property)⟩ :=
  strictK0Cup_of_of bot_le E F

/-- The cup product with values in the group with full support is the product in `K₀(X)`. -/
theorem strictK0Enlarge_mul_strictK0Enlarge (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    strictK0Enlarge (bot_le : ⊥ ≤ 𝒥) x * strictK0Enlarge (bot_le : ⊥ ≤ 𝒦) y =
      strictK0Cup bot_le x y := by
  rw [strictK0_mul_def, strictK0Cup_strictK0Enlarge_left, strictK0Cup_strictK0Enlarge_right]

/-- **The module `K₀^Y(X)` over the ring `K₀(X)`**: the scalar multiplication is the cup product
`[E] • [F] = [E ⊗ F]`. -/
noncomputable instance : Module (StrictK0 (⊥ : X.IdealSheafData)) (StrictK0 𝒥) where
  smul r x := strictK0Cup le_sup_right r x
  one_smul x := (strictK0Cup_one_left le_sup_right x).trans (by simp)
  mul_smul r s x := strictK0Cup_assoc bot_le le_sup_right le_sup_right le_sup_right r s x
  smul_zero r := map_zero (strictK0Cup le_sup_right r)
  smul_add r := map_add (strictK0Cup le_sup_right r)
  add_smul r s x := DFunLike.congr_fun (map_add (strictK0Cup le_sup_right) r s) x
  zero_smul x := DFunLike.congr_fun (map_zero (strictK0Cup le_sup_right)) x

/-- The action of `K₀(X)` on `K₀^Y(X)` is the cup product. -/
theorem strictK0_smul_def (r : StrictK0 (⊥ : X.IdealSheafData)) (x : StrictK0 𝒥) :
    r • x = strictK0Cup le_sup_right r x :=
  (rfl)

@[simp]
theorem strictK0_of_smul_of (E : (⊥ : X.IdealSheafData).strictComplexes.FullSubcategory)
    (F : 𝒥.strictComplexes.FullSubcategory) :
    (.of E : StrictK0 (⊥ : X.IdealSheafData)) • (.of F : StrictK0 𝒥) =
      .of ⟨tensorObj E.obj F.obj, strictComplexes_anti le_sup_right _
        (strictComplexes_sup_tensorObj E.property F.property)⟩ :=
  strictK0Cup_of_of le_sup_right E F

/-- The enlargement of supports is linear over `K₀(X)`. -/
@[simp]
theorem strictK0Enlarge_smul (h : 𝒦 ≤ 𝒥) (r : StrictK0 (⊥ : X.IdealSheafData)) (x : StrictK0 𝒥) :
    strictK0Enlarge h (r • x) = r • strictK0Enlarge h x := by
  rw [strictK0_smul_def, strictK0_smul_def, strictK0Enlarge_strictK0Cup,
    strictK0Cup_strictK0Enlarge_right]

/-- The cup product is linear over `K₀(X)` in the first variable. -/
@[simp]
theorem strictK0Cup_smul_left (h : ℒ ≤ 𝒥 ⊔ 𝒦) (r : StrictK0 (⊥ : X.IdealSheafData))
    (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    strictK0Cup h (r • x) y = r • strictK0Cup h x y :=
  strictK0Cup_assoc le_sup_right h h le_sup_right r x y

/-- The cup product is linear over `K₀(X)` in the second variable. -/
@[simp]
theorem strictK0Cup_smul_right (h : ℒ ≤ 𝒥 ⊔ 𝒦) (r : StrictK0 (⊥ : X.IdealSheafData))
    (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    strictK0Cup h x (r • y) = r • strictK0Cup h x y := by
  rw [strictK0Cup_comm, strictK0Cup_smul_left, strictK0Cup_comm]

/-- Forgetting the support `Y` of `x` and acting on `K₀^Z(X)` gives the cup product with values in
`K₀^Z(X)`. By `strictK0Enlarge_strictK0Cup`, this product is the image of the cup product with
values in `K₀^{Y ∩ Z}(X)`. -/
theorem strictK0Enlarge_bot_smul (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    strictK0Enlarge (bot_le : ⊥ ≤ 𝒥) x • y = strictK0Cup le_sup_right x y := by
  rw [strictK0_smul_def, strictK0Cup_strictK0Enlarge_left]

end Ring

/-- The class of a two-term complex `φ : E ⟶ E` with support in `Y = V(𝒥)` annihilates `K₀^Z(X)`
in `K₀^W(X)` whenever `Z ⊆ W`. For `φ` the multiplication by a function `a` on `𝒪_X` and
`Y = Z = W = V(a)`, this says that the class of the Koszul complex of `a` has square zero in
`K₀^{V(a)}(X)`. -/
theorem strictK0Cup_of_double_self_eq_zero {E : X.Modules} {i j : ℤ} (φ : E ⟶ E)
    (hij : (ComplexShape.up ℤ).Rel i j) (hφ : 𝒥.strictComplexes (double φ hij)) (h : ℒ ≤ 𝒦)
    (y : StrictK0 𝒦) : strictK0Cup (h.trans le_sup_right) (.of ⟨_, hφ⟩ : StrictK0 𝒥) y = 0 := by
  rw [← strictK0Enlarge_strictK0Cup le_sup_right h, ← strictK0Enlarge_bot_smul,
    strictK0Enlarge_of_double_self_eq_zero, zero_smul, map_zero]

/-! ### Inverse images -/

section Pullback

variable {X' X'' : FormalScheme.{u}} {𝒥' 𝒦' ℒ' : X'.IdealSheafData}
  [EssentiallySmall.{w₄} 𝒥'.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w₅} 𝒦'.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w} ℒ'.strictComplexes.FullSubcategory]

/-- **Inverse image preserves the cup product**: `f^* (x ∪ y) = f^* x ∪ f^* y`, for every morphism
`f : X' ⟶ X` of formal schemes and any choice of the supports in which the inverse images and the
products are taken. No flatness of `f` is needed. -/
theorem strictK0Pullback_strictK0Cup (f : X' ⟶ X) (h : ℒ ≤ 𝒥 ⊔ 𝒦) (h' : ℒ' ≤ 𝒥' ⊔ 𝒦')
    (h𝒥 : 𝒥' ≤ 𝒥.extension f) (h𝒦 : 𝒦' ≤ 𝒦.extension f) (hℒ : ℒ' ≤ ℒ.extension f)
    (x : StrictK0 𝒥) (y : StrictK0 𝒦) :
    strictK0Pullback f hℒ (strictK0Cup h x y) =
      strictK0Cup h' (strictK0Pullback f h𝒥 x) (strictK0Pullback f h𝒦 y) := by
  obtain ⟨E, rfl⟩ := QuasiIsoK0.of_surjective x
  obtain ⟨F, rfl⟩ := QuasiIsoK0.of_surjective y
  simp only [strictK0Cup_of_of, strictK0Pullback_of]
  -- the tensor product `⊗` of cochain complexes is by definition `tensorObj`
  exact QuasiIsoK0.of_congr ((Modules.pullback f).mapCochainTensorIso E.obj F.obj).symm _ _

section Ring

variable [EssentiallySmall.{w} (⊥ : X.IdealSheafData).strictComplexes.FullSubcategory]
  [EssentiallySmall.{w₂} (⊥ : X'.IdealSheafData).strictComplexes.FullSubcategory]
  [EssentiallySmall.{w₃} (⊥ : X''.IdealSheafData).strictComplexes.FullSubcategory]

/-- The inverse image of the class of the structure sheaf is the class of the structure sheaf. -/
@[simp]
theorem strictK0Pullback_one (f : X' ⟶ X)
    (h : (⊥ : X'.IdealSheafData) ≤ (⊥ : X.IdealSheafData).extension f) :
    strictK0Pullback f h 1 = 1 := by
  rw [strictK0_one_def, strictK0_one_def, strictK0Pullback_of]
  -- the unit `𝟙_` of cochain complexes is by definition `tensorUnit`
  exact QuasiIsoK0.of_congr (Modules.pullback f).mapCochainUnitIso.symm _ _

/-- Inverse image along `f : X' ⟶ X` is multiplicative on `K₀(X)`. -/
@[simp]
theorem strictK0Pullback_mul (f : X' ⟶ X)
    (h : (⊥ : X'.IdealSheafData) ≤ (⊥ : X.IdealSheafData).extension f)
    (x y : StrictK0 (⊥ : X.IdealSheafData)) :
    strictK0Pullback f h (x * y) = strictK0Pullback f h x * strictK0Pullback f h y := by
  rw [strictK0_mul_def, strictK0_mul_def]
  exact strictK0Pullback_strictK0Cup f bot_le bot_le h h h x y

/-- Inverse image along `f : X' ⟶ X` is semilinear: `f^* (r • x) = f^* r • f^* x` for `r` in `K₀(X)`
and `x` in `K₀^Y(X)`, where `Y = V(𝒥)`. -/
@[simp]
theorem strictK0Pullback_smul (f : X' ⟶ X) (h : 𝒥' ≤ 𝒥.extension f)
    (r : StrictK0 (⊥ : X.IdealSheafData)) (x : StrictK0 𝒥) :
    strictK0Pullback f h (r • x) =
      (strictK0Pullback f bot_le r : StrictK0 (⊥ : X'.IdealSheafData)) •
        strictK0Pullback f h x := by
  rw [strictK0_smul_def, strictK0_smul_def]
  exact strictK0Pullback_strictK0Cup f le_sup_right le_sup_right bot_le h h r x

/-- **The ring homomorphism `f^* : K₀(X) →+* K₀(X')`** of a morphism `f : X' ⟶ X` of formal
schemes. -/
noncomputable def strictK0PullbackRingHom (f : X' ⟶ X) :
    StrictK0 (⊥ : X.IdealSheafData) →+* StrictK0 (⊥ : X'.IdealSheafData) where
  __ := strictK0Pullback f bot_le
  map_one' := strictK0Pullback_one f _
  map_mul' := strictK0Pullback_mul f _

@[simp]
theorem strictK0PullbackRingHom_apply (f : X' ⟶ X) (x : StrictK0 (⊥ : X.IdealSheafData)) :
    strictK0PullbackRingHom f x =
      (strictK0Pullback f bot_le x : StrictK0 (⊥ : X'.IdealSheafData)) :=
  (rfl)

@[simp]
theorem strictK0PullbackRingHom_id :
    strictK0PullbackRingHom (𝟙 X) = RingHom.id (StrictK0 (⊥ : X.IdealSheafData)) :=
  RingHom.ext fun x ↦ by simp

/-- The ring homomorphisms `f^*` compose: `g^* ∘ f^* = (f ∘ g)^*`. -/
@[simp]
theorem strictK0PullbackRingHom_comp (g : X'' ⟶ X') (f : X' ⟶ X) :
    (strictK0PullbackRingHom g).comp (strictK0PullbackRingHom f :
      StrictK0 (⊥ : X.IdealSheafData) →+* StrictK0 (⊥ : X'.IdealSheafData)) =
      (strictK0PullbackRingHom (g ≫ f) :
        StrictK0 (⊥ : X.IdealSheafData) →+* StrictK0 (⊥ : X''.IdealSheafData)) :=
  RingHom.ext fun x ↦ by simp

end Ring

end Pullback

end TauCeti.FormalScheme.IdealSheafData
