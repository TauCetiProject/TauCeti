/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Square
public import TauCeti.LinearAlgebra.DirectSum.Pairing
public import TauCeti.LinearAlgebra.TensorProduct.Dual

/-!
# Ordered pairing on composable tensor squares

Reversing the arrows reverses the order of the tensor factors. The functional
on the last arrow of the original path is the second factor of the dual path.
Only paths through the same vertex pair nontrivially. This order follows
Mazorchuk–Ovsienko–Stroppel, *Quadratic duals, Koszul dual functors, and applications*,
§4.1, equation (4.1).

Freeness of the duals of the first arrows suffices for injectivity, even for arbitrary
vector spaces. For bijectivity of each block, only the last arrows need be finite projective.
With finite projective last arrows, finite middle support suffices for surjectivity
onto the full dual. Injectivity needs no support bound.
-/

public section

open DirectSum TensorProduct Module

namespace TauCeti.Quadratic

noncomputable section

variable (R : Type*) [CommSemiring R] {ι : Type*}
  (V : ι → ι → Type*) [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]

/-- Dualize the arrow spaces and reverse their endpoints. -/
abbrev reverseDual (i j : ι) := Dual R (V j i)

/-- Use the additive group of the direct sum of the dual tensor products.
The additive monoid of the dual is inferred before its group structure. -/
instance instAddCommGroupSquareReverseDual {R : Type*} [CommRing R]
    {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)] {i j : ι} :
    AddCommGroup (Square R (reverseDual R V) j i) :=
  @DirectSum.instAddCommGroup ι (fun x => Dual R (V i x) ⊗[R] Dual R (V x j))
    fun _ => inferInstance

namespace Square

/-- Pair the reversed square with the original square by matching middle vertices. -/
def pairing (i j : ι) : Square R (reverseDual R V) j i →ₗ[R] Dual R (Square R V i j) :=
  TauCeti.DirectSum.pairing (M := fun x => V x j ⊗[R] V i x)
    (N := fun x => Dual R (V i x) ⊗[R] Dual R (V x j)) fun x =>
      dualDistrib R (V x j) (V i x) ∘ₗ (TensorProduct.comm R _ _).toLinearMap

variable {V} {i j : ι}

theorem pairing_path (z : Square R (reverseDual R V) j i) (x : ι)
    (a : V x j) (b : V i x) :
    pairing R V i j z (path R x a b) =
      dualDistrib R (V x j) (V i x) (TensorProduct.comm R _ _ (z x)) (a ⊗ₜ[R] b) := by
  classical
  rw [pairing, path_eq_lof, TauCeti.DirectSum.pairing_lof, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

@[simp]
theorem pairing_path_path (x : ι) (f : Dual R (V i x)) (g : Dual R (V x j))
    (a : V x j) (b : V i x) :
    pairing R V i j (path (V := reverseDual R V) R x f g) (path R x a b) = g a * f b := by
  classical
  rw [pairing_path, path_eq_lof, lof_eq_of, of_eq_same, comm_tmul, dualDistrib_apply]

@[simp]
theorem pairing_path_path_of_ne {x y : ι} (h : x ≠ y)
    (f : Dual R (V i x)) (g : Dual R (V x j)) (a : V y j) (b : V i y) :
    pairing R V i j (path (V := reverseDual R V) R x f g) (path R y a b) = 0 := by
  classical
  rw [pairing_path, path_eq_lof, lof_eq_of, of_eq_of_ne _ _ _ h.symm, map_zero, map_zero,
    LinearMap.zero_apply]

variable {R}

/-- The pairing is injective when the duals of the first arrow spaces are free,
in particular over a field without dimension or support assumptions. -/
theorem pairing_injective [∀ x, Module.Free R (Dual R (V i x))] :
    Function.Injective (pairing R V i j) :=
  TauCeti.DirectSum.pairing_injective _ fun _ =>
    dualDistrib_injective.comp (TensorProduct.comm R _ _).injective

/-- The ordered pairing at a single middle vertex is bijective when the last
arrow space at that vertex is finite projective. -/
private theorem block_bijective (x : ι) [Module.Finite R (V x j)] [Projective R (V x j)] :
    Function.Bijective (dualDistrib R (V x j) (V i x) ∘ₗ
      (TensorProduct.comm R (Dual R (V i x)) (Dual R (V x j))).toLinearMap) :=
  dualDistrib_bijective_of_finite_projective_left.comp (TensorProduct.comm R _ _).bijective

/-- A finitely supported functional is represented if the last arrow space is finite
projective at each vertex where the functional is nonzero. -/
theorem mem_range_pairing_of_finite_support [DecidableEq ι] (φ : Dual R (Square R V i j))
    (hs : {x | φ ∘ₗ lof R ι (fun y => V y j ⊗[R] V i y) x ≠ 0}.Finite)
    (hf : ∀ x, φ ∘ₗ lof R ι (fun y => V y j ⊗[R] V i y) x ≠ 0 →
      Module.Finite R (V x j) ∧ Projective R (V x j)) :
    φ ∈ LinearMap.range (pairing R V i j) := by
  rw [pairing, TauCeti.DirectSum.mem_range_pairing_iff]
  refine ⟨fun x => ?_, hs⟩
  by_cases hx : φ ∘ₗ lof R ι (fun y => V y j ⊗[R] V i y) x = 0
  · rw [hx]
    exact Submodule.zero_mem _
  obtain ⟨h₁, h₂⟩ := hf x hx
  exact (block_bijective (R := R) (V := V) (i := i) (j := j) x).2 _

variable [∀ x, Module.Finite R (V x j)] [∀ x, Projective R (V x j)]

/-- Finite projectivity of the last arrows suffices for injectivity without a support bound. -/
theorem pairing_injective_of_finite_projective : Function.Injective (pairing R V i j) :=
  TauCeti.DirectSum.pairing_injective _ fun x => (block_bijective x).1

/-- With finite projective last arrows, finite middle support makes the pairing surjective. -/
theorem pairing_surjective (h : {x | Nontrivial (V x j ⊗[R] V i x)}.Finite) :
    Function.Surjective (pairing R V i j) := by
  rw [pairing, TauCeti.DirectSum.pairing_surjective_iff]
  refine ⟨fun x => (block_bijective x).2, h.subset fun x hx => ?_⟩
  by_contra hn
  have : Subsingleton (V x j ⊗[R] V i x) := not_nontrivial_iff_subsingleton.mp hn
  exact (not_nontrivial_iff_subsingleton.mpr inferInstance) hx

/-- The order-reversing comparison for a locally finite square. -/
def pairingEquiv (h : {x | Nontrivial (V x j ⊗[R] V i x)}.Finite) :
    Square R (reverseDual R V) j i ≃ₗ[R] Dual R (Square R V i j) :=
  LinearEquiv.ofBijective _ ⟨pairing_injective_of_finite_projective, pairing_surjective h⟩

@[simp]
theorem pairingEquiv_apply (h : {x | Nontrivial (V x j ⊗[R] V i x)}.Finite)
    (z : Square R (reverseDual R V) j i) : pairingEquiv h z = pairing R V i j z := (rfl)

end Square

end

end TauCeti.Quadratic
