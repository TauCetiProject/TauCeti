/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.BilinearForm.Isometry.WittExtension

/-!
# Witt's extension theorem for symplectic vector spaces

Let `(V, ω₁)` and `(W, ω₂)` be finite-dimensional real symplectic vector spaces of the same
dimension, `S` a subspace of `V` and `f : S → W` an injective linear map preserving the
restricted forms, `ω₂ (f x) (f y) = ω₁ x y`. **Witt's extension theorem** says that `f` is the
restriction of a linear symplectomorphism `e : V ≃ₗ[ℝ] W`
(`TauCeti.SymplecticForm.exists_isSymplectomorphism_extend`). The subspace `S` is arbitrary: it may
be isotropic, symplectic, or degenerate, with no hypothesis on the rank of the restricted form. The
case `S = 0` is the linear Darboux theorem, that any two symplectic vector spaces of the same
dimension are symplectomorphic (`TauCeti.SymplecticForm.exists_isSymplectomorphism`).

This is the real case of `LinearMap.BilinForm.IsAlt.exists_isometryEquiv_extend`, Witt's extension
theorem for nondegenerate alternating forms over an arbitrary field, where the proof is.

## Main results

* `TauCeti.SymplecticForm.exists_isSymplectomorphism_extend`: an injective linear map from a
  subspace preserving the forms extends to a symplectomorphism.
* `TauCeti.SymplecticForm.exists_isSymplectomorphism_extend_linearEquiv`: the same for a linear
  isomorphism between two subspaces.
* `TauCeti.SymplecticForm.exists_isSymplectomorphism_extend_of_injective`: the same for a subspace
  parametrized by an injective linear map.
* `TauCeti.SymplecticForm.exists_isSymplectomorphism_apply_eq`: a linear symplectomorphism matches
  any two pairs `(q, p)` and `(q', p')` with `ω₁(q, p) = 1 = ω₂(q', p')`.
* `TauCeti.SymplecticForm.exists_isSymplectomorphism`: two symplectic vector spaces of the same
  finite dimension are symplectomorphic.
* `TauCeti.SymplecticForm.exists_isSymplectomorphism_map_eq`: a linear symplectomorphism carries
  any Lagrangian subspace onto any other.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.1 (linear symplectic geometry).
* E. Artin, *Geometric Algebra*, Interscience, 1957, Chapter III, Theorem 3.9 (Witt's theorem).
-/

public section

namespace TauCeti

namespace SymplecticForm

open Module

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {ω₁ : SymplecticForm V} {ω₂ : SymplecticForm W}

/-- **Witt's extension theorem** for symplectic vector spaces. Between two finite-dimensional
symplectic vector spaces of the same dimension, an injective linear map from an arbitrary subspace
`S` preserving the restricted forms extends to a linear symplectomorphism. The subspace `S` need
not be symplectic: the restricted form may be degenerate, with no hypothesis on its rank. -/
theorem exists_isSymplectomorphism_extend [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W) (hdim : finrank ℝ V = finrank ℝ W)
    {S : Submodule ℝ V} (f : S →ₗ[ℝ] W) (hf : Function.Injective f)
    (hω : ∀ x y : S, ω₂ (f x) (f y) = ω₁ x y) :
    ∃ e : V ≃ₗ[ℝ] W, IsSymplectomorphism ω₁ ω₂ e ∧ ∀ x : S, e x = f x := by
  obtain ⟨e, hext⟩ := ω₁.isAlt.exists_isometryEquiv_extend ω₁.nondegenerate ω₂.isAlt
    ω₂.nondegenerate hdim f hf hω
  -- `simp` bridges the `IsometryEquiv` and `SymplecticForm` coercions and applies `map_app`.
  exact ⟨e.toLinearEquiv, isSymplectomorphism_iff.2 fun v w => by simp, hext⟩

/-- **Witt's extension theorem**, for a linear isomorphism `f : S ≃ₗ[ℝ] T` between subspaces of two
symplectic vector spaces of the same finite dimension: if `f` preserves the restricted forms, it
is the restriction of a linear symplectomorphism. -/
theorem exists_isSymplectomorphism_extend_linearEquiv [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    (hdim : finrank ℝ V = finrank ℝ W) {S : Submodule ℝ V} {T : Submodule ℝ W} (f : S ≃ₗ[ℝ] T)
    (hω : ∀ x y : S, ω₂ (f x) (f y) = ω₁ x y) :
    ∃ e : V ≃ₗ[ℝ] W, IsSymplectomorphism ω₁ ω₂ e ∧ ∀ x : S, e x = f x := by
  obtain ⟨e, he, hext⟩ := exists_isSymplectomorphism_extend ω₁ ω₂ hdim
    (T.subtype ∘ₗ f.toLinearMap) (T.injective_subtype.comp f.injective)
    fun x y => by simpa using hω x y
  exact ⟨e, he, fun x => by simpa using hext x⟩

/-- **Witt's extension theorem**, for a subspace given as the image of an injective linear map
`g : X → V`: if `f : X → W` is injective and `ω₂(f x, f y) = ω₁(g x, g y)`, then some linear
symplectomorphism `e` satisfies `e ∘ g = f`. -/
theorem exists_isSymplectomorphism_extend_of_injective [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W)
    (hdim : finrank ℝ V = finrank ℝ W) {X : Type*} [AddCommGroup X] [Module ℝ X]
    {g : X →ₗ[ℝ] V} {f : X →ₗ[ℝ] W} (hg : Function.Injective g) (hf : Function.Injective f)
    (hω : ∀ x y, ω₂ (f x) (f y) = ω₁ (g x) (g y)) :
    ∃ e : V ≃ₗ[ℝ] W, IsSymplectomorphism ω₁ ω₂ e ∧ ∀ x, e (g x) = f x := by
  let φ := LinearEquiv.ofInjective g hg
  obtain ⟨e, he, hext⟩ := exists_isSymplectomorphism_extend ω₁ ω₂ hdim
    (f ∘ₗ φ.symm.toLinearMap) (hf.comp φ.symm.injective) fun x y => by
      obtain ⟨x, rfl⟩ := φ.surjective x
      obtain ⟨y, rfl⟩ := φ.surjective y
      simpa [φ] using hω x y
  exact ⟨e, he, fun x => by simpa [φ] using hext (φ x)⟩

/-- If `ω₁(q, p) = 1` and `ω₂(q', p') = 1` in two symplectic vector spaces of the same finite
dimension, some linear symplectomorphism sends `q` to `q'` and `p` to `p'`. This is Witt's
extension theorem for the map `span {q, p} ≃ span {q', p'}` matching the two pairs. -/
theorem exists_isSymplectomorphism_apply_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hdim : finrank ℝ V = finrank ℝ W) {q p : V} {q' p' : W} (h : ω₁ q p = 1)
    (h' : ω₂ q' p' = 1) :
    ∃ e : V ≃ₗ[ℝ] W, IsSymplectomorphism ω₁ ω₂ e ∧ e q = q' ∧ e p = p' := by
  let b := Basis.span <| LinearIndependent.pair_symm_iff.1 <|
    ω₁.isAlt.linearIndependent_pair_of_apply_eq_one h
  let b' := Basis.span <| LinearIndependent.pair_symm_iff.1 <|
    ω₂.isAlt.linearIndependent_pair_of_apply_eq_one h'
  let f := b.equiv b' (Equiv.refl _)
  have hb (i : Fin 2) : (b i : V) = ![q, p] i := by simp [b, Basis.span_apply]
  have hf (i : Fin 2) : (f (b i) : W) = ![q', p'] i := by simp [f, b', Basis.span_apply]
  -- The two forms on `span {q, p}` agree on the basis `(q, p)`.
  have hω : ω₂.toBilinForm.compl₁₂ (Submodule.subtype _ ∘ₗ f.toLinearMap)
      (Submodule.subtype _ ∘ₗ f.toLinearMap) =
      ω₁.toBilinForm.compl₁₂ (Submodule.subtype _) (Submodule.subtype _) :=
    LinearMap.ext_basis b b fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hf, hb, h, h', ← ω₁.neg_eq q p, ← ω₂.neg_eq q' p']
  obtain ⟨e, he, hext⟩ := exists_isSymplectomorphism_extend_linearEquiv ω₁ ω₂ hdim f
    fun x y ↦ LinearMap.congr_fun₂ hω x y
  exact ⟨e, he, by simpa [hb, hf] using hext (b 0), by simpa [hb, hf] using hext (b 1)⟩

/-- **Linear Darboux theorem.** Two symplectic vector spaces of the same finite dimension are
linearly symplectomorphic. -/
theorem exists_isSymplectomorphism [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W) (hdim : finrank ℝ V = finrank ℝ W) :
    ∃ e : V ≃ₗ[ℝ] W, IsSymplectomorphism ω₁ ω₂ e := by
  obtain ⟨e, he, -⟩ := exists_isSymplectomorphism_extend ω₁ ω₂ hdim
    (0 : (⊥ : Submodule ℝ V) →ₗ[ℝ] W) (Function.injective_of_subsingleton _) fun x y => by
      rw [Subsingleton.elim x 0]
      simp
  exact ⟨e, he⟩

/-- **Lagrangian subspaces are linearly symplectomorphic.** For Lagrangian subspaces `L ⊆ V` and
`L' ⊆ W` of symplectic vector spaces of the same finite dimension, some linear symplectomorphism
`V ≃ W` carries `L` onto `L'`: any linear isomorphism `L ≃ L'` preserves the forms, which vanish on
both, and so extends by Witt's theorem. -/
theorem exists_isSymplectomorphism_map_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (ω₁ : SymplecticForm V) (ω₂ : SymplecticForm W) (hdim : finrank ℝ V = finrank ℝ W)
    {L : Submodule ℝ V} {L' : Submodule ℝ W} (hL : ω₁.IsLagrangian L)
    (hL' : ω₂.IsLagrangian L') :
    ∃ e : V ≃ₗ[ℝ] W, IsSymplectomorphism ω₁ ω₂ e ∧ L.map (e : V →ₗ[ℝ] W) = L' := by
  have hLL' : finrank ℝ L = finrank ℝ L' := by
    have := hL.two_mul_finrank
    have := hL'.two_mul_finrank
    omega
  let f : L ≃ₗ[ℝ] L' := LinearEquiv.ofFinrankEq L L' hLL'
  obtain ⟨e, he, hext⟩ := exists_isSymplectomorphism_extend_linearEquiv ω₁ ω₂ hdim f
    fun x y ↦ by
      rw [hL.symplecticForm_apply_eq_zero x.property y.property,
        hL'.symplecticForm_apply_eq_zero (f x).property (f y).property]
  refine ⟨e, he, le_antisymm ?_ fun y hy ↦ ⟨f.symm ⟨y, hy⟩, (f.symm ⟨y, hy⟩).property, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearEquiv.coe_coe, hext ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).property
  · rw [LinearEquiv.coe_coe, hext, LinearEquiv.apply_symm_apply]

end SymplecticForm

end TauCeti
