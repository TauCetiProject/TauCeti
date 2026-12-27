/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.IsSplittingField` and `TauCeti.Algebra.deg` occur in the statements below, and
-- `TauCeti.Algebra.isSplittingField_iff_deg` is how the splitting is assembled. This import also
-- re-exports `Mathlib.RingTheory.TensorProduct.Basic` (the `⊗[K]` notation and the algebra
-- structure on `L ⊗[K] A`) and, through `TauCeti.Algebra.CentralSimple.Degree`, the simplicity of
-- `L ⊗[K] A` as an instance -- which is what makes the action below faithful.
public import TauCeti.Algebra.CentralSimple.Splitting
-- `TauCeti.Bimodule` supplies the left-right action transported to the orientation used here.
public import TauCeti.Algebra.CentralSimple.Bimodule
public import TauCeti.Algebra.Algebra.Opposite
import TauCeti.RingTheory.Semisimple.EndAlgebra
public import Mathlib.RingTheory.TensorProduct.Maps
-- The quaternion algebras `ℍ[K,c₁,c₂,c₃]` occur in the statement of
-- `TauCeti.QuaternionAlgebra.isSplittingField_iff_nonempty_algHom`.
public import Mathlib.Algebra.Quaternion
-- Non-public: none of these appears in the type of an exported declaration. The tower law and the
-- dimension of an endomorphism algebra, the injective-implies-surjective criterion, the matrix
-- form of an endomorphism algebra, the faithfulness of a module over a simple ring and the
-- classification of modules over a simple algebra are used only inside proofs, and the complex
-- numbers, the real quaternions and the central simplicity of quaternion symbols only by the worked
-- examples.
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Subfields of a central simple algebra, and the ones that split it

Let `A` be a finite-dimensional central simple algebra over a field `K`. A **subfield** of `A` is a
field `L` together with a `K`-algebra homomorphism `f : L →ₐ[K] A`; no injectivity hypothesis is
needed, because a ring homomorphism out of a field into a nontrivial ring is automatically
injective (`RingHom.injective`), so `f` really does exhibit `L` as a subfield of `A`.

This file proves three facts about such an `L`:

* its degree is bounded by the degree of the algebra,
  `Module.finrank K L ≤ TauCeti.Algebra.deg K A`;
* when that bound is attained, **`L` splits `A`**: `L ⊗[K] A ≃ₐ[L] M_{deg K A}(L)`;
* conversely, **every field of degree `deg K A` that splits `A` is a subfield of `A`**.

The first two say that a subfield of degree `deg K A` is a *maximal* subfield -- nothing bigger
fits -- and that a maximal subfield of that degree is a splitting field. This is the classical
route to a splitting field that stays inside the algebra, in contrast with the algebraically
closed extension of `TauCeti/Algebra/CentralSimple/Splitting.lean`, which leaves it.

## The module that does the work

Both statements come from one construction. A subfield `f : L →ₐ[K] A` makes `A` into an
`A`-`L`-bimodule: `A` acts on the left by multiplication and `L` on the right through `f`. Because
`L` is *commutative* this right action is packaged as a left action of the scalar extension
`L ⊗[K] A` itself -- no opposite algebra is needed on the `L` side -- and the resulting module is
`TauCeti.BaseChangeModule f`, with `l ⊗ₜ a` acting by `x ↦ a * x * f l`.

Restricting that action along `L → L ⊗[K] A` makes `BaseChangeModule f` an `L`-vector space, of
dimension `Module.finrank K A / Module.finrank K L` by the tower law, and the action becomes an
`L`-algebra homomorphism

`TauCeti.BaseChangeModule.toEndL f : L ⊗[K] A →ₐ[L] Module.End L (BaseChangeModule f)`.

It is **injective**, because `L ⊗[K] A` is a simple ring (base change of a central simple algebra)
and a nontrivial module over a simple ring is faithful
(`TauCeti.faithfulSMul_of_isSimpleRing`). Everything else is dimension counting: writing
`n = deg K A`, `d = Module.finrank K L` and `m = Module.finrank L (BaseChangeModule f)`, injectivity
gives `n ^ 2 ≤ m ^ 2` and the tower law gives `d * m = n ^ 2`, whence `d ≤ n`; and when `d = n` the
two dimensions agree, so the injection is onto and `L ⊗[K] A` *is* the endomorphism algebra
`Module.End L (BaseChangeModule f)`, a matrix algebra of size `m = n`.

## From a splitting back to a subfield

Let `L` split `A` and let `[L : K] = n = deg K A`. Through the splitting, `A` acts `L`-linearly on
`V = L ^ n`, and `V` has dimension `n * n` over `K`, which is the dimension of `A`. Modules over a
simple algebra are classified by their dimension
(`IsSimpleRing.nonempty_linearEquiv_of_finrank_eq`), so `V` is isomorphic to the left `A`-module
`A`. The action of `L` on `V` commutes with the action of `A`, so it is a homomorphism from `L` to
`End_A(V) ≃ End_A(A) ≃ Aᵐᵒᵖ`. Since `L` is commutative, this is a homomorphism `L →ₐ[K] A`. The
argument has no restriction on the characteristic, and `A` can be a division algebra, a matrix
algebra, or neither.

## Main results

* `TauCeti.BaseChangeModule`: `A` as a module over the scalar extension `L ⊗[K] A`, with the action
  `TauCeti.BaseChangeModule.toEnd` and its `L`-algebra form `TauCeti.BaseChangeModule.toEndL`.
* `TauCeti.BaseChangeModule.toEndL_injective`: the action is faithful.
* `TauCeti.Algebra.finrank_le_deg`: **a subfield of a central simple algebra has degree at most the
  degree of the algebra.**
* `TauCeti.BaseChangeModule.algEquivEnd` and `TauCeti.Algebra.isSplittingField_of_finrank_eq_deg`:
  **a subfield of degree `deg K A` splits `A`**, through the identification
  `L ⊗[K] A ≃ₐ[L] Module.End L (BaseChangeModule f)`.
* `TauCeti.Algebra.nonempty_algHom_mulOpposite_of_finrank_eq`: an algebra that acts `A`-linearly on
  a module of the dimension of `A` maps to `Aᵐᵒᵖ`.
* `TauCeti.Algebra.nonempty_algHom_of_finrank_eq`: a commutative algebra that acts `A`-linearly on
  an `A`-module of the dimension of `A` maps to `A`.
* `TauCeti.Algebra.IsSplittingField.nonempty_algHom_of_finrank_eq_deg`: **a splitting field of
  degree `deg K A` embeds in `A`**.
* `TauCeti.Algebra.isSplittingField_iff_nonempty_algHom`: a field of degree `deg K A` splits `A`
  exactly when it embeds in `A`.
* `TauCeti.QuaternionAlgebra.isSplittingField_iff_nonempty_algHom`: a quadratic extension splits a
  quaternion algebra exactly when it embeds in it.
* `TauCeti.Algebra.bijective_of_finrank_eq_deg`: a subfield of degree `deg K A` is **maximal**: any
  subfield of `A` receiving it does so by an isomorphism.

## Implementation notes

`TauCeti.BaseChangeModule f` reuses `TauCeti.Bimodule` from
`TauCeti/Algebra/CentralSimple/Bimodule.lean` with codomain `Aᵐᵒᵖ` and the opposite of `f`. Its
scalar action is transported along `A ≃ₐ[K] Aᵐᵒᵖᵐᵒᵖ`, giving the required orientation over
`L ⊗[K] A`:
`l ⊗ₜ a` acts by `x ↦ a * x * f l`. This orientation makes the conclusion land on the tensor
product occurring in `TauCeti.Algebra.IsSplittingField`, rather than on its opposite.

The `L`-module structure on `TauCeti.BaseChangeModule f` is defined by restricting scalars along
`algebraMap L (L ⊗[K] A)` rather than as a separate right-multiplication action, which is what
makes `TauCeti.BaseChangeModule.toEndL` available as `Algebra.lsmul` and the scalar towers
formal. The `K`-structure is the one `A` already has, so `TauCeti.BaseChangeModule.of` is the
identity linear equivalence and dimensions over `K` transfer by `rfl`-like transport.

Nothing here needs `A` to be a division algebra: the classical statement is about a maximal
subfield of a central *division* algebra, but the argument only uses simplicity of `L ⊗[K] A`, so
it is stated for every finite-dimensional central simple `A`. What a division algebra adds is the
*existence* of a subfield attaining the bound, which is a separate question, settled by
`TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg` in
`TauCeti/Algebra/CentralSimple/MaximalSubfield/Separable.lean`.

## References

See P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Section 2.2, and
R. S. Pierce, *Associative Algebras*, GTM 88, Chapter 13. For quadratic subfields of quaternion
algebras, see J. Voight, *Quaternion Algebras*, GTM 288, 5.4.7.
-/

public section

namespace TauCeti

open scoped TensorProduct

/-! ### The algebra as a module over its scalar extension -/

section Defs

variable {K L A : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A]

/-- `A` regarded as a module over the scalar extension `L ⊗[K] A`, along a `K`-algebra homomorphism
`f : L →ₐ[K] A` out of a **commutative** algebra: the pure tensor `l ⊗ₜ a` acts by
`x ↦ a * x * f l`.

Equivalently this is the `A`-`L`-bimodule `A`, with `A` acting on the left by multiplication and
`L` on the right through `f`; commutativity of `L` is what lets the right action be packaged as a
left action of `L ⊗[K] A` with no opposite algebra. It is a type synonym for `A` so that `A` itself
is left without an `L ⊗[K] A`-action, and so that different subfields can act at the same time. -/
@[expose] def BaseChangeModule (f : L →ₐ[K] A) : Type _ :=
  Bimodule (f.toOppositeOfComm)

namespace BaseChangeModule

variable (f : L →ₐ[K] A)

instance : AddCommMonoid (BaseChangeModule f) :=
  inferInstanceAs (AddCommMonoid (Bimodule (f.toOppositeOfComm)))

-- Conditional, so that the endomorphism ring of `BaseChangeModule f` is a ring and not merely a
-- semiring when `A` is one; nothing in the construction itself needs the negation.
instance {A : Type*} [Ring A] [Algebra K A] (f : L →ₐ[K] A) : AddCommGroup (BaseChangeModule f) :=
  inferInstanceAs (AddCommGroup (Bimodule (f.toOppositeOfComm)))

instance : Module K (BaseChangeModule f) :=
  inferInstanceAs (Module K (Bimodule (f.toOppositeOfComm)))

instance [Nontrivial A] : Nontrivial (BaseChangeModule f) :=
  inferInstanceAs (Nontrivial (Bimodule (f.toOppositeOfComm)))

instance [Module.Finite K A] : Module.Finite K (BaseChangeModule f) :=
  Module.Finite.equiv ((MulOpposite.opLinearEquiv K).trans (Bimodule.of (f.toOppositeOfComm)))

/-- `BaseChangeModule f` is `A` again as a `K`-module: only the `L ⊗[K] A`-action is new. -/
def of : A ≃ₗ[K] BaseChangeModule f :=
  (MulOpposite.opLinearEquiv K).trans (Bimodule.of (f.toOppositeOfComm))

/-- Linear maps out of `BaseChangeModule f` are determined by their values on `of f x`. -/
@[ext]
theorem linearMap_ext {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R (BaseChangeModule f)]
    [Module R M] {φ ψ : BaseChangeModule f →ₗ[R] M} (h : ∀ x, φ (of f x) = ψ (of f x)) :
    φ = ψ :=
  LinearMap.ext fun x ↦ by rw [← (of f).apply_symm_apply x, h]

noncomputable instance : Module (L ⊗[K] A) (BaseChangeModule f) :=
  Module.compHom (M := Bimodule (f.toOppositeOfComm))
    (Algebra.TensorProduct.lTensor (S := K) L (AlgEquiv.opOp K A).toAlgHom).toRingHom

/-- The action of `L ⊗[K] A` on `A` defining `BaseChangeModule f`, as a `K`-algebra homomorphism
into `Module.End K A`, transported from `TauCeti.Bimodule.toEnd`. -/
noncomputable def toEnd : L ⊗[K] A →ₐ[K] Module.End K A :=
  ((MulOpposite.opLinearEquiv K).conjAlgEquiv K).symm.toAlgHom.comp
    ((Bimodule.toEnd (f.toOppositeOfComm)).comp
      (Algebra.TensorProduct.lTensor (S := K) L (AlgEquiv.opOp K A).toAlgHom))

/-- A pure tensor `l ⊗ₜ a` acts on `x : A` through `toEnd f` by `x ↦ a * x * f l`. -/
@[simp]
theorem toEnd_tmul_apply (l : L) (a x : A) : toEnd f (l ⊗ₜ a) x = a * x * f l := by
  simp [toEnd, mul_assoc]

/-- A scalar `r : L ⊗[K] A` acts on `BaseChangeModule f` through `toEnd f`. This is the defining
equation of the module structure, and the single place it is unfolded: everything else rewrites
with it instead of reasoning up to definitional equality. -/
theorem smul_def (r : L ⊗[K] A) (x : A) : r • of f x = of f (toEnd f r x) := by
  change Algebra.TensorProduct.lTensor (S := K) L (AlgEquiv.opOp K A).toAlgHom r •
      Bimodule.of (f.toOppositeOfComm) (MulOpposite.op x) =
    Bimodule.of (f.toOppositeOfComm) (MulOpposite.op (toEnd f r x))
  rw [Bimodule.smul_def]
  rfl

/-- A pure tensor `l ⊗ₜ a` acts on `BaseChangeModule f` by `x ↦ a * x * f l`. -/
@[simp]
theorem smul_of (l : L) (a x : A) : (l ⊗ₜ a : L ⊗[K] A) • of f x = of f (a * x * f l) := by
  rw [smul_def, toEnd_tmul_apply]

instance : IsScalarTower K (L ⊗[K] A) (BaseChangeModule f) where
  smul_assoc c r x := by
    rw [← (of f).apply_symm_apply x, smul_def, smul_def, map_smul (toEnd f),
      LinearMap.smul_apply, map_smul (of f)]

noncomputable instance : Module L (BaseChangeModule f) :=
  Module.compHom (M := BaseChangeModule f) (algebraMap L (L ⊗[K] A))

/-- `L` acts on `BaseChangeModule f` through its image in `L ⊗[K] A`. This is the defining equation
of the `L`-module structure; `TauCeti.BaseChangeModule.lsmul_of` reads it off concretely. -/
theorem lsmul_def (l : L) (x : BaseChangeModule f) :
    l • x = (algebraMap L (L ⊗[K] A) l) • x := rfl

/-- Concretely, `L` acts on `BaseChangeModule f` by **right multiplication** through `f`. This is
the right action the type synonym exists to carry, and the reason the pairing with the left action
of `A` needs `L` to be commutative. -/
@[simp]
theorem lsmul_of (l : L) (x : A) : l • of f x = of f (x * f l) := by
  rw [lsmul_def, Algebra.TensorProduct.algebraMap_apply, smul_of, one_mul,
    Algebra.algebraMap_self_apply]

instance : IsScalarTower L (L ⊗[K] A) (BaseChangeModule f) where
  smul_assoc l r x := by
    rw [lsmul_def, Algebra.smul_def, mul_smul]

instance : SMulCommClass (L ⊗[K] A) L (BaseChangeModule f) where
  smul_comm r l x := by
    simp only [lsmul_def, ← mul_smul, Algebra.commutes]

instance : IsScalarTower K L (BaseChangeModule f) where
  smul_assoc c l x := by
    have h : algebraMap L (L ⊗[K] A) (c • l) = c • algebraMap L (L ⊗[K] A) l := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    rw [lsmul_def, lsmul_def, h, smul_assoc]

/-- Over the base field nothing has changed: `BaseChangeModule f` has the dimension of `A`. -/
theorem finrank_eq : Module.finrank K (BaseChangeModule f) = Module.finrank K A :=
  (of f).symm.finrank_eq

end BaseChangeModule

end Defs

/-! ### The action of the scalar extension is faithful -/

section Field

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  {A : Type*} [Ring A] [Algebra K A] (f : L →ₐ[K] A)

namespace BaseChangeModule

/-- The tower law for `A`, with its `L`-module structure induced by `f`. -/
theorem finrank_mul_finrank :
    Module.finrank K L * Module.finrank L (BaseChangeModule f) = Module.finrank K A := by
  rw [Module.finrank_mul_finrank K L (BaseChangeModule f), finrank_eq]

/-- The action of `L ⊗[K] A` on `BaseChangeModule f` as an `L`-algebra homomorphism. -/
noncomputable def toEndL : L ⊗[K] A →ₐ[L] Module.End L (BaseChangeModule f) :=
  _root_.Algebra.lsmul L L (BaseChangeModule f)

@[simp]
theorem toEndL_apply (r : L ⊗[K] A) (x : BaseChangeModule f) : toEndL f r x = r • x := by
  simp [toEndL]

/-- The action of the scalar extension on `BaseChangeModule f` is faithful. -/
theorem toEndL_injective [Algebra.IsCentral K A] [IsSimpleRing A] :
    Function.Injective (toEndL f) := by
  have : FaithfulSMul (L ⊗[K] A) (BaseChangeModule f) := faithfulSMul_of_isSimpleRing
  exact fun r r' h ↦ eq_of_smul_eq_smul (α := BaseChangeModule f) fun m ↦ by
    simpa using LinearMap.congr_fun h m

variable [FiniteDimensional K A]

instance : Module.Finite L (BaseChangeModule f) :=
  Module.Finite.of_restrictScalars_finite K L (BaseChangeModule f)

variable [Algebra.IsCentral K A] [IsSimpleRing A]

-- The dimension inequality obtained from the faithful scalar-extension action.
private theorem finrank_le_finrank_mul_finrank :
    Module.finrank K A
      ≤ Module.finrank L (BaseChangeModule f) * Module.finrank L (BaseChangeModule f) := by
  have h := (toEndL f).toLinearMap.finrank_le_finrank_of_injective (toEndL_injective f)
  rwa [Module.finrank_baseChange, Module.finrank_linearMap] at h

/-- If `L` has degree `deg K A`, then `BaseChangeModule f` has dimension `deg K A` over `L`. -/
theorem finrank_eq_deg (h : Module.finrank K L = Algebra.deg K A) :
    Module.finrank L (BaseChangeModule f) = Algebra.deg K A := by
  have hmul := finrank_mul_finrank f
  rw [h, ← Algebra.deg_sq K A, sq] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Algebra.deg_pos K A) hmul

/-- The scalar extension by a subfield of degree `deg K A` is isomorphic to the algebra of
`L`-linear endomorphisms of `BaseChangeModule f`. -/
noncomputable def algEquivEnd (h : Module.finrank K L = Algebra.deg K A) :
    L ⊗[K] A ≃ₐ[L] Module.End L (BaseChangeModule f) :=
  AlgEquiv.ofBijective (toEndL f) <| by
    have hdim : Module.finrank L (L ⊗[K] A)
        = Module.finrank L (Module.End L (BaseChangeModule f)) := by
      rw [Module.finrank_baseChange, Module.finrank_linearMap, finrank_eq_deg f h, ← sq,
        Algebra.deg_sq]
    exact ⟨toEndL_injective f,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (toEndL f).toLinearMap)
        hdim).1 (toEndL_injective f)⟩

/-- The equivalence `algEquivEnd f h` sends a scalar-extension element to its action on
`BaseChangeModule f`. -/
@[simp]
theorem algEquivEnd_apply (h : Module.finrank K L = Algebra.deg K A) (r : L ⊗[K] A)
    (x : BaseChangeModule f) : algEquivEnd f h r x = r • x :=
  toEndL_apply f r x

end BaseChangeModule

/-! ### Subfields, their degrees, and the splitting theorem -/

namespace Algebra

/-- **An algebra acting on a module as large as `A` maps to `Aᵐᵒᵖ`.** Let `A` be a
finite-dimensional simple `K`-algebra, and let a `K`-algebra `C` act on an `A`-module `V` by
`A`-linear maps. If `V` and `A` have the same dimension over `K`, then `V` is the regular
`A`-module, so `C` acts by right multiplications. -/
theorem nonempty_algHom_mulOpposite_of_finrank_eq [IsSimpleRing A] [FiniteDimensional K A]
    {C : Type*} [Semiring C] [Algebra K C] (V : Type*) [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [Module C V] [IsScalarTower K C V] [SMulCommClass C A V]
    (h : Module.finrank K V = Module.finrank K A) : Nonempty (C →ₐ[K] Aᵐᵒᵖ) := by
  have : FiniteDimensional K V :=
    Module.finite_of_finrank_pos (by rw [h]; exact Module.finrank_pos)
  -- `C` maps to `End_A(V) ≃ End_A(A) ≃ Aᵐᵒᵖ`.
  obtain ⟨φ⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := A) K h
  exact ⟨((φ.conjAlgEquiv K).trans (AlgEquiv.moduleEndSelf K).symm).toAlgHom.comp
    (_root_.Algebra.lsmul K A V)⟩

/-- **A commutative algebra acting on a module as large as `A` maps to `A`.** This is
`TauCeti.Algebra.nonempty_algHom_mulOpposite_of_finrank_eq` for a commutative `C`. -/
theorem nonempty_algHom_of_finrank_eq [IsSimpleRing A] [FiniteDimensional K A] {C : Type*}
    [CommRing C] [Algebra K C] (V : Type*) [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [Module C V] [IsScalarTower K C V] [SMulCommClass C A V]
    (h : Module.finrank K V = Module.finrank K A) : Nonempty (C →ₐ[K] A) := by
  obtain ⟨g⟩ := nonempty_algHom_mulOpposite_of_finrank_eq (C := C) V h
  exact ⟨(AlgHom.opComm g).comp (AlgEquiv.toOpposite K C).toAlgHom⟩

/-- **A splitting field of degree `deg K A` embeds in `A`.** Central simplicity and
finite-dimensionality of `A` need not be assumed, because they follow from the splitting. -/
theorem IsSplittingField.nonempty_algHom_of_finrank_eq_deg [Nontrivial A]
    (h : IsSplittingField K A L) (hL : Module.finrank K L = deg K A) :
    Nonempty (L →ₐ[K] A) := by
  have := h.finiteDimensional
  have : FiniteDimensional K L :=
    Module.finite_of_finrank_pos (by rw [hL]; exact deg_pos K A)
  have := h.isSimpleRing
  obtain ⟨e⟩ := h.nonempty_algEquiv_matrix_deg
  -- `A` and `L` act on `V = Lⁿ` by commuting `K`-linear maps, where `n = deg K A = [L : K]`.
  let V := Fin (deg K A) → L
  let f : A →ₐ[K] Module.End L V := h.nonempty_algHom_end.some
  let _ : Module A V := Module.compHom V f.toRingHom
  have := f.isScalarTower_compHom (M := V)
  have : SMulCommClass L A V := ⟨fun l a v ↦ ((f a).map_smul l v).symm⟩
  have hdim : Module.finrank K V = Module.finrank K A := by
    rw [← Module.finrank_mul_finrank K L V, Module.finrank_fin_fun, hL,
      finrank_eq_sq_of_algEquiv_matrix K A L e, sq]
  exact nonempty_algHom_of_finrank_eq V hdim

variable [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- A subfield of a central simple algebra has degree at most the degree of the algebra. -/
theorem finrank_le_deg (f : L →ₐ[K] A) : Module.finrank K L ≤ deg K A := by
  have hmul := BaseChangeModule.finrank_mul_finrank f
  have hle := BaseChangeModule.finrank_le_finrank_mul_finrank f
  rw [← deg_sq K A, sq] at hmul hle
  have hdm : deg K A ≤ Module.finrank L (BaseChangeModule f) :=
    Nat.mul_self_le_mul_self_iff.1 hle
  refine Nat.le_of_mul_le_mul_right ?_ (deg_pos K A)
  calc Module.finrank K L * deg K A
      ≤ Module.finrank K L * Module.finrank L (BaseChangeModule f) :=
        Nat.mul_le_mul_left _ hdm
    _ = deg K A * deg K A := hmul

/-- A subfield of degree `deg K A` is a splitting field of `A`. -/
theorem isSplittingField_of_finrank_eq_deg (f : L →ₐ[K] A)
    (h : Module.finrank K L = deg K A) : IsSplittingField K A L :=
  (isSplittingField_iff_deg K A L).2
    ⟨(BaseChangeModule.algEquivEnd f h).trans
      (endAlgEquivMatrix L (BaseChangeModule f) (BaseChangeModule.finrank_eq_deg f h))⟩

/-- **A field of degree `deg K A` splits the central simple algebra `A` exactly when it embeds in
`A`.** -/
theorem isSplittingField_iff_nonempty_algHom (h : Module.finrank K L = deg K A) :
    IsSplittingField K A L ↔ Nonempty (L →ₐ[K] A) :=
  ⟨fun hs ↦ hs.nonempty_algHom_of_finrank_eq_deg h,
    fun ⟨f⟩ ↦ isSplittingField_of_finrank_eq_deg f h⟩

/-- If subfields `L` and `L'` of `A` satisfy `Module.finrank K L = deg K A`, then every
`K`-algebra homomorphism `L →ₐ[K] L'` is bijective. -/
theorem bijective_of_finrank_eq_deg {L' : Type*} [Field L'] [Algebra K L']
    (g : L' →ₐ[K] A) (i : L →ₐ[K] L') (h : Module.finrank K L = deg K A) :
    Function.Bijective i := by
  have : FiniteDimensional K L' := Module.Finite.of_injective g.toLinearMap g.injective
  have : FiniteDimensional K L := Module.Finite.of_injective i.toLinearMap i.injective
  have hle : Module.finrank K L ≤ Module.finrank K L' :=
    i.toLinearMap.finrank_le_finrank_of_injective i.injective
  have hge : Module.finrank K L' ≤ Module.finrank K L := h ▸ finrank_le_deg g
  exact ⟨i.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := i.toLinearMap) (le_antisymm hle hge)).1 i.injective⟩

end Algebra

end Field

/-! ### Quadratic subfields of quaternion algebras -/

section Quaternion

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] {c₁ c₂ c₃ : K}
  [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]] [IsSimpleRing ℍ[K,c₁,c₂,c₃]]

/-- **A quadratic extension splits a quaternion algebra exactly when it embeds in it.** The
quaternion algebra is assumed central simple, and it can be a division algebra or a matrix algebra.
For a symbol `ℍ[K,a,b]` with `a` and `b` units and `2` invertible in `K`, instance search finds
both assumptions in a file that also imports `TauCeti.Algebra.Quaternion.CentralSimple`. -/
theorem QuaternionAlgebra.isSplittingField_iff_nonempty_algHom (h : Module.finrank K L = 2) :
    Algebra.IsSplittingField K ℍ[K,c₁,c₂,c₃] L ↔ Nonempty (L →ₐ[K] ℍ[K,c₁,c₂,c₃]) :=
  Algebra.isSplittingField_iff_nonempty_algHom <| h.trans <| Eq.symm <|
    Algebra.deg_eq_of_finrank_eq_sq (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num)

end Quaternion

section RightMultiplication

open _root_.Module

section Semiring

variable {K : Type*} [CommSemiring K] {A : Type*} [Semiring A] [Algebra K A]
  (L : Type*) [CommSemiring L] [Algebra K L] {B : Type*} [Semiring B]
  [Algebra L B] [Algebra K B] [IsScalarTower K L B]

/-! ### Right multiplication through `g` -/

namespace BaseChangeModule

variable (g : B →ₐ[K] A)

/-- The action of `L ⊗[K] A` on `A` through `g ∘ algebraMap L B` commutes with right
multiplication by the image of `g`. -/
theorem toEnd_mul_apply (r : L ⊗[K] A) (x : A) (b : B) :
    toEnd (g.comp (IsScalarTower.toAlgHom K L B)) r (x * g b) =
      toEnd (g.comp (IsScalarTower.toAlgHom K L B)) r x * g b := by
  induction r using TensorProduct.inductionOn with
  | tmul l a =>
    simp only [toEnd_tmul_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', mul_assoc,
      ← map_mul, Algebra.commutes]
  | add r s hr hs => simp only [map_add, LinearMap.add_apply, hr, hs, add_mul]

/-- Right multiplication by `g b`, as an endomorphism of the `L ⊗[K] A`-module `A`. -/
noncomputable def mulRight (b : B) :
    Module.End (L ⊗[K] A) (BaseChangeModule (g.comp (IsScalarTower.toAlgHom K L B))) where
  toFun x := of _ ((of _).symm x * g b)
  map_add' x y := by simp only [map_add, add_mul]
  map_smul' r x := by
    obtain ⟨x, rfl⟩ := (of (g.comp (IsScalarTower.toAlgHom K L B))).surjective x
    simp only [smul_def, LinearEquiv.symm_apply_apply, toEnd_mul_apply L, RingHom.id_apply]

/-- Right multiplication through `g` agrees with multiplication on underlying elements. -/
@[simp]
theorem mulRight_of (b : B) (x : A) :
    mulRight L g b (of _ x) = of _ (x * g b) := by
  simp only [mulRight, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]

/-- Right multiplication through `g`, as an `L`-algebra homomorphism out of `Bᵐᵒᵖ`. -/
noncomputable def mulRightAlgHom :
    Bᵐᵒᵖ →ₐ[L]
      Module.End (L ⊗[K] A) (BaseChangeModule (g.comp (IsScalarTower.toAlgHom K L B))) where
  toFun b := mulRight L g b.unop
  map_one' := by
    ext x
    rw [MulOpposite.unop_one, mulRight_of, map_one g, mul_one, one_apply_eq_self]
  map_mul' b c := by
    ext x
    rw [MulOpposite.unop_mul, mul_apply_eq_comp, mulRight_of, mulRight_of, mulRight_of,
      map_mul g, mul_assoc]
  map_zero' := by
    ext x
    rw [MulOpposite.unop_zero, mulRight_of, map_zero g, mul_zero, map_zero, LinearMap.zero_apply]
  map_add' b c := by
    ext x
    rw [MulOpposite.unop_add, LinearMap.add_apply, mulRight_of, mulRight_of, mulRight_of, map_add g,
      mul_add, map_add]
  commutes' l := by
    ext x
    simp only [MulOpposite.algebraMap_apply, MulOpposite.unop_op, mulRight_of,
      Module.algebraMap_end_apply, lsmul_of, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']


/-- Evaluating the right-multiplication homomorphism gives multiplication on underlying elements. -/
@[simp]
theorem mulRightAlgHom_of (b : Bᵐᵒᵖ) (x : A) :
    mulRightAlgHom L g b (of _ x) = of _ (x * g b.unop) :=
  mulRight_of L g b.unop x

end BaseChangeModule

end Semiring

/-! ### The centralizer of the subfield -/

section FiniteDimensional

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] (L : Type*) [Field L]
  [Algebra K L] {B : Type*} [Ring B] [Algebra L B] [Algebra K B] [IsScalarTower K L B]

variable [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] [IsSimpleRing B]

namespace BaseChangeModule

variable (g : B →ₐ[K] A)

/-- When `[L : K] · dim_K B = dim_K A`, that is when `g` maps `B` onto the centralizer of the image
of `L`, right multiplication through `g` is an isomorphism `Bᵐᵒᵖ ≃ End_{L ⊗[K] A} A`. -/
theorem mulRightAlgHom_bijective
    (hdim : finrank K L * finrank K B = finrank K A) : Function.Bijective (mulRightAlgHom L g) := by
  have : FiniteDimensional K B :=
    FiniteDimensional.of_injective g.toLinearMap g.toRingHom.injective
  have : FiniteDimensional L B := Module.Finite.of_restrictScalars_finite K L B
  have hinj : Function.Injective (mulRightAlgHom L g) := (mulRightAlgHom L g).toRingHom.injective
  refine ⟨hinj, ?_⟩
  set f := g.comp (IsScalarTower.toAlgHom K L B)
  -- With `d = [L : K]`, `e = dim_L B` and `n = dim_K A`, the dimension hypothesis reads
  -- `d * d * e = n`, the tower law gives `dim_L A = d * e`, and the dimension of the
  -- endomorphism algebra `X` satisfies `X * n = (d * e)²`; so `X = e`.
  have : FiniteDimensional K L := FiniteDimensional.of_injective f.toLinearMap f.toRingHom.injective
  have hn := hdim
  rw [← Module.finrank_mul_finrank K L B, ← mul_assoc] at hn
  have hV : finrank L (BaseChangeModule f) = finrank K L * finrank L B :=
    Nat.eq_of_mul_eq_mul_left finrank_pos ((finrank_mul_finrank f).trans (by rw [← hn, mul_assoc]))
  have hE := IsSimpleRing.finrank_end_mul_finrank_eq_sq L (R := L ⊗[K] A) (M := BaseChangeModule f)
  rw [Module.finrank_baseChange, hV, ← hn] at hE
  have hX : finrank L (Module.End (L ⊗[K] A) (BaseChangeModule f)) = finrank L Bᵐᵒᵖ := by
    rw [← (MulOpposite.opLinearEquiv L).finrank_eq]
    refine Nat.eq_of_mul_eq_mul_right (m := finrank K L * finrank K L * finrank L B) ?_ ?_
    · rw [hn]
      exact finrank_pos
    · rw [hE]
      ring
  have : FiniteDimensional L (Module.End (L ⊗[K] A) (BaseChangeModule f)) :=
    Module.finite_of_finrank_pos (hX ▸ finrank_pos)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mulRightAlgHom L g).toLinearMap) hX.symm).1 hinj

end BaseChangeModule

end FiniteDimensional

end RightMultiplication

/-! ### Worked examples -/

section Examples

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

/-- **`ℂ` is a maximal subfield of the real quaternions.** The `ℝ`-algebra homomorphism sending
`Complex.I` to the quaternion `i` exhibits `ℂ` as a subfield of `ℍ[ℝ]`, and its degree `2` is the
degree of `ℍ[ℝ]`, which by `TauCeti.Algebra.finrank_le_deg` is the largest a subfield can have. -/
example : ∃ _ : ℂ →ₐ[ℝ] ℍ[ℝ], Module.finrank ℝ ℂ = Algebra.deg ℝ ℍ[ℝ] := by
  have hI : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -1 := by ext <;> simp
  refine ⟨Complex.lift ⟨_, hI⟩, ?_⟩
  rw [Complex.finrank_real_complex,
    Algebra.deg_eq_of_finrank_eq_sq (K := ℝ) (A := ℍ[ℝ]) (n := 2)
      (by rw [Quaternion.finrank_eq_four]; norm_num)]

/-- **`ℂ` splits the real quaternions, as a maximal subfield.** This is the same conclusion as the
example in `TauCeti/Algebra/CentralSimple/Splitting.lean`, but reached from inside `ℍ[ℝ]`: there it
came from `ℂ` being algebraically closed, here from `ℂ` being a subfield of the right degree. -/
example : Algebra.IsSplittingField ℝ ℍ[ℝ] ℂ := by
  have hI : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -1 := by ext <;> simp
  refine Algebra.isSplittingField_of_finrank_eq_deg (Complex.lift ⟨_, hI⟩) ?_
  rw [Complex.finrank_real_complex,
    Algebra.deg_eq_of_finrank_eq_sq (K := ℝ) (A := ℍ[ℝ]) (n := 2)
      (by rw [Quaternion.finrank_eq_four]; norm_num)]

/-- **No subfield of `ℍ[ℝ]` is bigger than `ℂ`.** Every subfield of the real quaternions has degree
at most `2`; there is no room for a cubic or quartic one, even though `ℍ[ℝ]` has dimension `4` over
`ℝ`. This is the negative half of maximality, and it needs the general bound: it does not follow
from the splitting of `ℍ[ℝ]` by `ℂ` alone. -/
example (L : Type) [Field L] [Algebra ℝ L] (f : L →ₐ[ℝ] ℍ[ℝ]) : Module.finrank ℝ L ≤ 2 := by
  have h : Algebra.deg ℝ ℍ[ℝ] = 2 :=
    Algebra.deg_eq_of_finrank_eq_sq (by rw [Quaternion.finrank_eq_four]; norm_num)
  exact h ▸ Algebra.finrank_le_deg f

/-- **Quadratic subfields of a quaternion symbol.** Over a field in which `2` is invertible, a
quadratic extension splits the symbol `ℍ[K,a,b]` exactly when it embeds in it. -/
example {K : Type*} [Field K] [Invertible (2 : K)] (a b : Kˣ) {L : Type*} [Field L] [Algebra K L]
    (h : Module.finrank K L = 2) :
    Algebra.IsSplittingField K ℍ[K,(a : K),(b : K)] L ↔
      Nonempty (L →ₐ[K] ℍ[K,(a : K),(b : K)]) :=
  QuaternionAlgebra.isSplittingField_iff_nonempty_algHom h

/-- **The split case.** Every extension splits a matrix algebra over the base field, so `ℂ` embeds
in the algebra of real `2 × 2` matrices, which is not a division algebra. -/
example : Nonempty (ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :=
  (Algebra.isSplittingField_matrix ℝ ℂ 2).nonempty_algHom_of_finrank_eq_deg (by simp)

end Examples

end TauCeti
