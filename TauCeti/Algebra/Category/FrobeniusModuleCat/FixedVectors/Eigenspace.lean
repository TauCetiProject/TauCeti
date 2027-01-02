/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Twist

/-!
# Eigenspaces of linearized Frobenius modules over a ring of constants

Let `(S, σ)` be a commutative ring with an endomorphism and `c : A →+* S` a ring homomorphism whose
image is fixed by `σ`. For a unit `b` of `S`, the vectors `m` of a linearized Frobenius module `M`
over `(S, σ)` with `F m = b m` are the vectors fixed by the Frobenius of the twist of `M` by `b⁻¹`.
So they form an `A`-module `M^{F = b}`, which is functorial in `M`. The unit `b` need not be fixed
by `σ`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.eigenspace`: the `A`-module `M^{F = b}`.
* `TauCeti.FrobeniusModuleCat.eigenspaceι`: the inclusion `M^{F = b} → M`.
* `TauCeti.FrobeniusModuleCat.eigenspaceLift`: the universal property of `M^{F = b}`.
* `TauCeti.FrobeniusModuleCat.eigenspaceFunctor`: the functor `M ↦ M^{F = b}`.

## Main results

* `TauCeti.FrobeniusModuleCat.mem_range_eigenspaceι_iff`: the image of `M^{F = b}` in `M` is
  `{m | F m = b m}`.
-/

public section

noncomputable section

open CategoryTheory Function

universe v u

namespace TauCeti.FrobeniusModuleCat

variable {A : Type v} {S : Type u} [CommRing A] [CommRing S] {σ : S →+* S}
  (M : FrobeniusModuleCat σ) (c : A →+* S) (hc : ∀ a, σ (c a) = c a) (b : Sˣ)

/-- **The eigenspace** `M^{F = b}` of a linearized Frobenius module `M` over `(S, σ)` for a unit `b`
of `S`, as a module over a ring `A` with a map `c : A →+* S` whose image is fixed by `σ`: the
vectors fixed by the Frobenius of the twist of `M` by `b⁻¹`. -/
abbrev eigenspace : ModuleCat.{u} A :=
  (fixedVectors c hc).obj (M.twist b⁻¹)

/-- The inclusion `M^{F = b} → M`, semilinear along `c`. -/
abbrev eigenspaceι : M.eigenspace c hc b →ₛₗ[c] M.carrier :=
  (M.twist b⁻¹).fixedVectorsι c hc

/-- The image of `M^{F = b} → M` is `{m | F m = b m}`. -/
theorem mem_range_eigenspaceι_iff {m : M.carrier} :
    m ∈ Set.range (M.eigenspaceι c hc b) ↔ M.frobenius m = (b : S) • m :=
  (mem_range_fixedVectorsι_iff c hc _).trans (M.twist_inv_frobenius_apply_eq_self_iff b m)

/-- The image `m` in `M` of an element of `M^{F = b}` satisfies `F m = b m`. -/
@[simp]
theorem frobenius_eigenspaceι (x : M.eigenspace c hc b) :
    M.frobenius (M.eigenspaceι c hc b x) = (b : S) • M.eigenspaceι c hc b x :=
  (M.mem_range_eigenspaceι_iff c hc b).1 ⟨x, rfl⟩

/-- The eigenspace for the unit `1` is the module of fixed vectors. -/
@[simp]
theorem eigenspace_one : M.eigenspace c hc 1 = (fixedVectors c hc).obj M := by
  rw [eigenspace, inv_one, twist_one]

section Lift

variable {M c} {P : Type*} [AddCommGroup P] [Module A P]

/-- **Universal property of the eigenspace.** A map `h : P → M` from an `A`-module, semilinear
along `c` and with `F (h x) = b h(x)` for all `x`, factors through an `A`-linear map
`P → M^{F = b}`. -/
def eigenspaceLift (h : P →ₛₗ[c] M.carrier) (hF : ∀ x, M.frobenius (h x) = (b : S) • h x) :
    P →ₗ[A] M.eigenspace c hc b :=
  fixedVectorsLift (M := M.twist b⁻¹) hc h
    fun x ↦ (M.twist_inv_frobenius_apply_eq_self_iff b _).2 (hF x)

@[simp]
theorem eigenspaceι_eigenspaceLift (h : P →ₛₗ[c] M.carrier)
    (hF : ∀ x, M.frobenius (h x) = (b : S) • h x) (x : P) :
    M.eigenspaceι c hc b (eigenspaceLift hc b h hF x) = h x :=
  fixedVectorsι_fixedVectorsLift hc _ _ x

end Lift

/-- **The functor `M ↦ M^{F = b}`** from linearized Frobenius modules over `(S, σ)` to `A`-modules.
Its body is exposed since the type of `(eigenspaceFunctor c hc b).map g` is a map
`M^{F = b} → N^{F = b}` only after unfolding it. -/
@[expose]
def eigenspaceFunctor : FrobeniusModuleCat σ ⥤ ModuleCat.{u} A :=
  twistFunctor b⁻¹ ⋙ fixedVectors c hc

/-- The functor of eigenspaces takes `M` to `M^{F = b}`. -/
@[simp]
theorem eigenspaceFunctor_obj : (eigenspaceFunctor c hc b).obj M = M.eigenspace c hc b :=
  (rfl)

/-- The functor of eigenspaces takes a morphism `g` to the map induced on fixed vectors by the
twist of `g`. -/
theorem eigenspaceFunctor_map {M N : FrobeniusModuleCat σ} (g : M ⟶ N) :
    (eigenspaceFunctor c hc b).map g = (fixedVectors c hc).map ((twistFunctor b⁻¹).map g) :=
  (rfl)

/-- On eigenspaces, the map induced by a morphism `g` is `g`. -/
@[simp]
theorem eigenspaceι_map {M N : FrobeniusModuleCat σ} (g : M ⟶ N) (x : M.eigenspace c hc b) :
    N.eigenspaceι c hc b ((eigenspaceFunctor c hc b).map g x) =
      g.hom.f (M.eigenspaceι c hc b x) := by
  rw [eigenspaceFunctor_map]
  refine (fixedVectorsι_map c hc _ x).trans ?_
  rw [twistFunctor_map_hom_f]

end TauCeti.FrobeniusModuleCat
