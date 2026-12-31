/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Twist

/-!
# Eigenvectors of linearized Frobenius modules over a ring of constants

Let `(S, σ)` be a commutative ring with an endomorphism and `c : A →+* S` a ring homomorphism whose
image is fixed by `σ`. For a unit `b` of `S`, the vectors `m` of a linearized Frobenius module `M`
over `(S, σ)` with `F m = b m` are the vectors fixed by the Frobenius of the twist of `M` by `b⁻¹`.
So they form an `A`-module `M^{F = b}`, which is functorial in `M`. The unit `b` need not be fixed
by `σ`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.eigenvectors`: the `A`-module `M^{F = b}`.
* `TauCeti.FrobeniusModuleCat.eigenvectorsι`: the inclusion `M^{F = b} → M`.
* `TauCeti.FrobeniusModuleCat.eigenvectorsLift`: the universal property of `M^{F = b}`.
* `TauCeti.FrobeniusModuleCat.eigenvectorsFunctor`: the functor `M ↦ M^{F = b}`.

## Main results

* `TauCeti.FrobeniusModuleCat.mem_range_eigenvectorsι_iff`: the image of `M^{F = b}` in `M` is
  `{m | F m = b m}`.
-/

public section

noncomputable section

open CategoryTheory Function

universe v u

namespace TauCeti.FrobeniusModuleCat

variable {A : Type v} {S : Type u} [CommRing A] [CommRing S] {σ : S →+* S}
  (M : FrobeniusModuleCat σ) (c : A →+* S) (hc : ∀ a, σ (c a) = c a) (b : Sˣ)

/-- **The eigenvectors** `M^{F = b}` of a linearized Frobenius module `M` over `(S, σ)` for a unit
`b` of `S`, as a module over a ring `A` with a map `c : A →+* S` whose image is fixed by `σ`: the
vectors fixed by the Frobenius of the twist of `M` by `b⁻¹`. -/
abbrev eigenvectors : ModuleCat.{u} A :=
  (fixedVectors c hc).obj (M.twist b⁻¹)

/-- The inclusion `M^{F = b} → M`, semilinear along `c`. -/
abbrev eigenvectorsι : M.eigenvectors c hc b →ₛₗ[c] M.carrier :=
  (M.twist b⁻¹).fixedVectorsι c hc

/-- The image of `M^{F = b} → M` is `{m | F m = b m}`. -/
theorem mem_range_eigenvectorsι_iff {m : M.carrier} :
    m ∈ Set.range (M.eigenvectorsι c hc b) ↔ M.frobenius m = (b : S) • m :=
  (mem_range_fixedVectorsι_iff c hc _).trans (M.twist_inv_frobenius_apply_eq_self_iff b m)

/-- The Frobenius of `M` acts on `M^{F = b}` by `b`. -/
@[simp]
theorem frobenius_eigenvectorsι (x : M.eigenvectors c hc b) :
    M.frobenius (M.eigenvectorsι c hc b x) = (b : S) • M.eigenvectorsι c hc b x :=
  (M.mem_range_eigenvectorsι_iff c hc b).1 ⟨x, rfl⟩

/-- The eigenvectors for the unit `1` are the fixed vectors. -/
@[simp]
theorem eigenvectors_one : M.eigenvectors c hc 1 = (fixedVectors c hc).obj M := by
  rw [eigenvectors, inv_one, twist_one]

section Lift

variable {M c} {P : Type*} [AddCommGroup P] [Module A P]

/-- **Universal property of the eigenvectors.** A map `h : P → M` from an `A`-module, semilinear
along `c` and with `F (h x) = b h(x)` for all `x`, factors through an `A`-linear map
`P → M^{F = b}`. -/
def eigenvectorsLift (h : P →ₛₗ[c] M.carrier) (hF : ∀ x, M.frobenius (h x) = (b : S) • h x) :
    P →ₗ[A] M.eigenvectors c hc b :=
  fixedVectorsLift (M := M.twist b⁻¹) hc h
    fun x ↦ (M.twist_inv_frobenius_apply_eq_self_iff b _).2 (hF x)

@[simp]
theorem eigenvectorsι_eigenvectorsLift (h : P →ₛₗ[c] M.carrier)
    (hF : ∀ x, M.frobenius (h x) = (b : S) • h x) (x : P) :
    M.eigenvectorsι c hc b (eigenvectorsLift hc b h hF x) = h x :=
  fixedVectorsι_fixedVectorsLift hc _ _ x

end Lift

/-- **The functor `M ↦ M^{F = b}`** from linearized Frobenius modules over `(S, σ)` to `A`-modules.
Its body is exposed since the type of `(eigenvectorsFunctor c hc b).map g` is a map
`M^{F = b} → N^{F = b}` only after unfolding it. -/
@[expose]
def eigenvectorsFunctor : FrobeniusModuleCat σ ⥤ ModuleCat.{u} A :=
  twistFunctor b⁻¹ ⋙ fixedVectors c hc

/-- The functor of eigenvectors takes `M` to `M^{F = b}`. -/
@[simp]
theorem eigenvectorsFunctor_obj : (eigenvectorsFunctor c hc b).obj M = M.eigenvectors c hc b :=
  (rfl)

/-- The functor of eigenvectors takes a morphism `g` to the map induced on fixed vectors by the
twist of `g`. -/
theorem eigenvectorsFunctor_map {M N : FrobeniusModuleCat σ} (g : M ⟶ N) :
    (eigenvectorsFunctor c hc b).map g = (fixedVectors c hc).map ((twistFunctor b⁻¹).map g) :=
  (rfl)

/-- On eigenvectors, the map induced by a morphism `g` is `g`. -/
@[simp]
theorem eigenvectorsι_map {M N : FrobeniusModuleCat σ} (g : M ⟶ N) (x : M.eigenvectors c hc b) :
    N.eigenvectorsι c hc b ((eigenvectorsFunctor c hc b).map g x) =
      g.hom.f (M.eigenvectorsι c hc b x) := by
  rw [eigenvectorsFunctor_map]
  refine (fixedVectorsι_map c hc _ x).trans ?_
  rw [twistFunctor_map_hom_f]

end TauCeti.FrobeniusModuleCat
