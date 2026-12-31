/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Regular class functions

For a commutative Hopf algebra `H` over a commutative semiring `k`, with affine group scheme
`G = Spec H`, a regular class function is a function `f ∈ H` with `f(g x g⁻¹) = f(x)` for all
points `g, x` of `G` with values in every commutative `k`-algebra, nonreduced ones included.
They form the subalgebra `classFunctions k H`, defined as the equalizer of the coordinate map
of left conjugation `c* : H → H ⊗[k] H` and the second-factor inclusion `f ↦ 1 ⊗ f`. It is the
coordinate algebra of the conjugacy quotient `Spec H → Spec (classFunctions k H)`, the algebra
`O(G)^G` of invariants of the conjugation action of `G` on itself.

The equalizer presentation and the pointwise description agree
(`TauCeti.HopfAlgebra.mem_classFunctions_iff_forall`): the forward direction evaluates the
equation `c*(f) = 1 ⊗ f` at a pair of points, and the converse takes the two universal
tensor-factor points of `H ⊗[k] H`, whose conjugate is `c*` itself.

A bialgebra map `H' → H`, that is a morphism of group schemes `Spec H → Spec H'`, sends class
functions to class functions (`TauCeti.HopfAlgebra.classFunctionsMap`), functorially. Every
function is a class function exactly when the group is commutative, that is when `H` is
cocommutative (`TauCeti.HopfAlgebra.classFunctions_eq_top_iff_isCocomm`); for instance every
Laurent polynomial is a class function on the multiplicative group.

## Main declarations

* `TauCeti.HopfAlgebra.classFunctions`: the subalgebra of regular class functions.
* `TauCeti.HopfAlgebra.mem_classFunctions_iff`: the equalizer equation `c*(f) = 1 ⊗ f`.
* `TauCeti.HopfAlgebra.mem_classFunctions_iff_forall`: invariance under conjugation of points
  with values in every commutative algebra; `mem_classFunctions_iff_forall_commRing` restricts to
  commutative rings when `H` is a ring.
* `TauCeti.HopfAlgebra.pointConjugationAlgHom_apply_of_mem_classFunctions`: conjugation by a
  rational point fixes class functions.
* `TauCeti.HopfAlgebra.convPow_id_apply_mem_classFunctions`: the power maps `x ↦ x ^ n` pull class
  functions back to class functions.
* `TauCeti.HopfAlgebra.antipode_mem_classFunctions`: the inversion `x ↦ x⁻¹` pulls class functions
  back to class functions.
* `TauCeti.HopfAlgebra.mem_classFunctions_of_isGroupLikeElem`: characters are class functions.
* `IsGroupLikeElem.mem_classFunctions`: the characters `G → 𝔾ₘ` are class functions.
* `TauCeti.HopfAlgebra.classFunctionsMap`: the algebra map of class functions induced by a
  bialgebra map, with `classFunctionsMap_id` and `classFunctionsMap_comp`.
* `TauCeti.HopfAlgebra.classFunctions_eq_top_iff_isCocomm`: all functions are class functions
  exactly for commutative group schemes.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  §6.
* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, arXiv:2103.09945, §5.1.3.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace HopfAlgebra

universe u v w

section Semiring

variable (k : Type u) (H : Type v) [CommSemiring k] [CommSemiring H] [_root_.HopfAlgebra k H]

/-- The algebra of **regular class functions** of a commutative Hopf algebra `H` over `k`: the
equalizer of the coordinate map of left conjugation `H → H ⊗[k] H` (conjugating point in the first
factor) and the second-factor inclusion `f ↦ 1 ⊗ f`. An element lies in it exactly when its values
at `g * x * g⁻¹` and at `x` agree for all points with values in every commutative `k`-algebra
(`TauCeti.HopfAlgebra.mem_classFunctions_iff_forall`). It is the coordinate algebra of the
conjugacy quotient of `Spec H`. -/
noncomputable def classFunctions : Subalgebra k H :=
  AlgHom.equalizer (conjugationAlgHom (R := k) (H := H))
    (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H))

/-- The class functions are the equalizer of the coordinate map of conjugation and the
second-factor inclusion. -/
theorem classFunctions_eq_equalizer :
    classFunctions k H =
      AlgHom.equalizer (conjugationAlgHom (R := k) (H := H))
        (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H)) :=
  (rfl)

variable {k H}

/-- An element is a class function exactly when the coordinate map of conjugation sends it to
`1 ⊗ f`. -/
@[simp]
theorem mem_classFunctions_iff {f : H} :
    f ∈ classFunctions k H ↔ conjugationAlgHom (R := k) (H := H) f = 1 ⊗ₜ[k] f :=
  AlgHom.mem_equalizer _ _ f

/-- A class function takes the same value at `g * x * g⁻¹` and at `x`, for points `g` and `x`
with values in any commutative `k`-algebra. -/
theorem apply_mul_mul_inv_of_mem_classFunctions {f : H} (hf : f ∈ classFunctions k H)
    {A : Type w} [CommSemiring A] [Algebra k A] (g x : WithConv (H →ₐ[k] A)) :
    (g * x * g⁻¹).ofConv f = x.ofConv f := by
  rw [← productMap_comp_conjugationAlgHom g x, AlgHom.comp_apply, mem_classFunctions_iff.mp hf,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]

/-- **Conjugation by a rational point fixes every class function.** -/
theorem pointConjugationAlgHom_apply_of_mem_classFunctions {f : H}
    (hf : f ∈ classFunctions k H) (g : WithConv (H →ₐ[k] k)) :
    pointConjugationAlgHom g f = f := by
  simpa [mem_classFunctions_iff.mp hf] using LinearMap.apply_pointConjugationAlgHom LinearMap.id g f

/-- An element is a class function as soon as it is invariant under conjugating the universal
second-factor point `includeRight` of `H ⊗[k] H` by the universal first-factor point
`includeLeft`. -/
theorem mem_classFunctions_of_apply_conj_universal {f : H}
    (h : (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) *
        toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) *
        (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H))⁻¹).ofConv f =
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) f) :
    f ∈ classFunctions k H := by
  have hc := comp_conjugationAlgHom (R := k) (H := H) (AlgHom.id k (H ⊗[k] H))
  simp only [AlgHom.id_comp] at hc
  rw [mem_classFunctions_iff, hc, h, Algebra.TensorProduct.includeRight_apply]

/-- **Class functions are the conjugation-invariant functions.** An element `f` is a class
function exactly when `f(g * x * g⁻¹) = f(x)` for all points `g` and `x` with values in every
commutative `k`-algebra. Algebras in the universe of `H` suffice: the converse uses only the two
universal tensor-factor points of `H ⊗[k] H`. -/
theorem mem_classFunctions_iff_forall {f : H} :
    f ∈ classFunctions k H ↔ ∀ (A : Type v) [CommSemiring A] [Algebra k A]
      (g x : WithConv (H →ₐ[k] A)), (g * x * g⁻¹).ofConv f = x.ofConv f :=
  ⟨fun hf _ _ _ g x ↦ apply_mul_mul_inv_of_mem_classFunctions hf g x,
    fun h ↦ mem_classFunctions_of_apply_conj_universal (h _ _ _)⟩

/-- A group-like element, that is a character of the group, is a class function. -/
theorem mem_classFunctions_of_isGroupLikeElem {f : H} (hf : IsGroupLikeElem k f) :
    f ∈ classFunctions k H := by
  refine mem_classFunctions_iff_forall.2 fun A _ _ g x ↦ ?_
  let χ : GroupLike k H := ⟨f, hf⟩
  have h : χ.characterValue A (g * x * g⁻¹) = χ.characterValue A x := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  rwa [← Units.val_inj, χ.val_characterValue, χ.val_characterValue] at h

/-- **Class functions pull back to class functions under the power maps**: if `f` is a class
function, then so is `x ↦ f(x ^ n)`. The coordinate map of `x ↦ x ^ n` is the `n`-th convolution
power of the identity of `H`. -/
theorem convPow_id_apply_mem_classFunctions {f : H} (hf : f ∈ classFunctions k H) (n : ℕ) :
    (toConv (AlgHom.id k H) ^ n).ofConv f ∈ classFunctions k H := by
  refine mem_classFunctions_iff_forall.mpr fun A _ _ g x ↦ ?_
  rw [AlgHom.ofConv_convPow_id_apply, AlgHom.ofConv_convPow_id_apply, conj_pow,
    apply_mul_mul_inv_of_mem_classFunctions hf]

/-- **Class functions pull back to class functions under inversion**: if `f` is a class function,
then so is `x ↦ f(x⁻¹)`, which is the antipode of `f`. -/
theorem antipode_mem_classFunctions {f : H} (hf : f ∈ classFunctions k H) :
    HopfAlgebraStruct.antipode k f ∈ classFunctions k H := by
  refine mem_classFunctions_iff_forall.mpr fun A _ _ g x ↦ ?_
  rw [← algHom_inv_apply, ← algHom_inv_apply, conj_inv,
    apply_mul_mul_inv_of_mem_classFunctions hf]

/-- **Group-like elements are class functions**: a homomorphism `G → 𝔾ₘ` takes values in a
commutative group, so it is constant on conjugacy classes. -/
theorem _root_.IsGroupLikeElem.mem_classFunctions {f : H} (hf : IsGroupLikeElem k f) :
    f ∈ classFunctions k H := by
  refine mem_classFunctions_iff_forall.mpr fun A _ _ g x ↦ ?_
  have h : (⟨f, hf⟩ : GroupLike k H).characterValue A (g * x * g⁻¹) =
      (⟨f, hf⟩ : GroupLike k H).characterValue A x := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  simpa only [GroupLike.val_characterValue] using congrArg Units.val h

/-- The class functions are the whole coordinate algebra exactly when the coordinate map of
conjugation is the second-factor inclusion. -/
theorem classFunctions_eq_top_iff :
    classFunctions k H = ⊤ ↔
      conjugationAlgHom (R := k) (H := H) = Algebra.TensorProduct.includeRight := by
  refine ⟨fun h ↦ AlgHom.ext fun f ↦ mem_classFunctions_iff.mp (h ▸ Algebra.mem_top),
    fun h ↦ eq_top_iff.mpr fun f _ ↦ mem_classFunctions_iff.mpr (by simp [h])⟩

/-- **Every function is a class function exactly on a commutative group scheme.** The class
functions of `H` are all of `H` if and only if `H` is cocommutative: the conjugation action is
trivial exactly when the two universal tensor-factor points commute. -/
theorem classFunctions_eq_top_iff_isCocomm :
    classFunctions k H = ⊤ ↔ _root_.Coalgebra.IsCocomm k H := by
  rw [classFunctions_eq_top_iff, ← commute_includeLeft_includeRight_iff_isCocomm,
    ← (WithConv.toConv_injective (A := H →ₐ[k] H ⊗[k] H)).eq_iff, toConv_conjugationAlgHom,
    Bialgebra.TensorProduct.includeLeft_toAlgHom, Bialgebra.TensorProduct.includeRight_toAlgHom,
    mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- On a commutative group scheme every function is a class function. -/
@[simp]
theorem classFunctions_eq_top [_root_.Coalgebra.IsCocomm k H] : classFunctions k H = ⊤ :=
  classFunctions_eq_top_iff_isCocomm.mpr inferInstance

end Semiring

section Ring

variable {k : Type u} {H : Type v} [CommSemiring k] [CommRing H] [_root_.HopfAlgebra k H]

/-- When `H` is a ring, class functions are detected by conjugation of points with values in
commutative rings, rather than semirings: the universal tensor-factor points of `H ⊗[k] H`
already take values in a ring. -/
theorem mem_classFunctions_iff_forall_commRing {f : H} :
    f ∈ classFunctions k H ↔ ∀ (A : Type v) [CommRing A] [Algebra k A]
      (g x : WithConv (H →ₐ[k] A)), (g * x * g⁻¹).ofConv f = x.ofConv f :=
  ⟨fun hf _ _ _ g x ↦ apply_mul_mul_inv_of_mem_classFunctions hf g x,
    fun h ↦ mem_classFunctions_of_apply_conj_universal (h _ _ _)⟩

end Ring

section Map

variable {k : Type u} [CommSemiring k]
variable {H₁ : Type v} {H₂ : Type w} {H₃ : Type*} [CommSemiring H₁] [CommSemiring H₂]
  [CommSemiring H₃] [_root_.HopfAlgebra k H₁] [_root_.HopfAlgebra k H₂] [_root_.HopfAlgebra k H₃]

/-- A bialgebra map, that is a morphism of group schemes in the opposite direction, sends class
functions to class functions. -/
theorem map_mem_classFunctions (φ : H₁ →ₐc[k] H₂) {f : H₁} (hf : f ∈ classFunctions k H₁) :
    φ f ∈ classFunctions k H₂ := by
  rw [mem_classFunctions_iff] at hf ⊢
  have h := congrArg (fun ψ : H₁ →ₐ[k] H₂ ⊗[k] H₂ ↦ ψ f)
    (tensorProduct_map_comp_conjugationAlgHom (R := k) (H := H₁) φ)
  simp only [AlgHom.comp_apply, hf, Algebra.TensorProduct.map_tmul, map_one] at h
  exact h.symm

/-- The image of the class functions under a bialgebra map consists of class functions. -/
theorem map_classFunctions_le (φ : H₁ →ₐc[k] H₂) :
    (classFunctions k H₁).map (φ : H₁ →ₐ[k] H₂) ≤ classFunctions k H₂ := by
  rintro _ ⟨f, hf, rfl⟩
  exact map_mem_classFunctions φ hf

/-- The algebra map of class functions induced by a bialgebra map `H₁ → H₂`, the restriction of
that map. Geometrically it is the map of conjugacy quotients induced by a morphism of group
schemes `Spec H₂ → Spec H₁`. -/
noncomputable def classFunctionsMap (φ : H₁ →ₐc[k] H₂) :
    classFunctions k H₁ →ₐ[k] classFunctions k H₂ :=
  ((φ : H₁ →ₐ[k] H₂).comp (classFunctions k H₁).val).codRestrict _
    fun f ↦ map_mem_classFunctions φ f.property

@[simp]
theorem coe_classFunctionsMap (φ : H₁ →ₐc[k] H₂) (f : classFunctions k H₁) :
    (classFunctionsMap φ f : H₂) = φ f :=
  (rfl)

/-- The induced map of class functions is the restriction of the bialgebra map. -/
theorem val_comp_classFunctionsMap (φ : H₁ →ₐc[k] H₂) :
    (classFunctions k H₂).val.comp (classFunctionsMap φ) =
      (φ : H₁ →ₐ[k] H₂).comp (classFunctions k H₁).val :=
  AlgHom.ext fun _ ↦ coe_classFunctionsMap φ _

@[simp]
theorem classFunctionsMap_id :
    classFunctionsMap (BialgHom.id k H₁) = AlgHom.id k (classFunctions k H₁) :=
  AlgHom.ext fun _ ↦ Subtype.ext (coe_classFunctionsMap _ _)

theorem classFunctionsMap_comp (ψ : H₂ →ₐc[k] H₃) (φ : H₁ →ₐc[k] H₂) :
    classFunctionsMap (ψ.comp φ) = (classFunctionsMap ψ).comp (classFunctionsMap φ) :=
  AlgHom.ext fun _ ↦ Subtype.ext (coe_classFunctionsMap _ _)

end Map

end HopfAlgebra

end TauCeti
