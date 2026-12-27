/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import TauCeti.RepresentationTheory.Invariants.Semisimple

/-!
# The equivariant Jacobson–Morozov theorem

Let a group `Γ` act on a finite-dimensional Lie algebra `L` over a field of characteristic zero by
Lie algebra automorphisms, and suppose that the representation is semisimple. Let `(h, e, f)` be an
`sl₂` triple such that every element of `Γ` multiplies `e` by a scalar. Then `e` belongs to an
`sl₂` triple `(h', e, f')` whose neutral element `h'` is fixed by `Γ`. The action on `f'` is then by
the inverse scalars.

The neutral elements of the triples containing `e` are the points of the affine space `h + 𝔲` with
`𝔲 = ker (ad e) ⊓ [e, L]`. Both this affine space and `𝔲` are stable under `Γ`, so `h` is a fixed
vector of `L / 𝔲`. By semisimplicity it lifts to a fixed vector of `L`.

For the action of a Weil group through a homomorphism `ρ` to a complex reductive group and a
nilpotent element `e` with `Ad(ρ(w)) e = ‖w‖ e`, this is the refinement of the Jacobson–Morozov
theorem that turns a Weil–Deligne parameter into a homomorphism from the product of the Weil group
and `SL₂`.

## Main results

* `IsSl2Triple.exists_isSl2Triple_forall_apply_h_eq`: the equivariant Jacobson–Morozov theorem.
* `IsSl2Triple.apply_f_eq_of_apply_h_eq`: an automorphism that fixes `h` and multiplies `e` by `c`
  multiplies `f` by `c⁻¹`.

## References

* B. H. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, Duke Math. J.
  **154** (2010), 431–508, Lemma 2.1.
* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. **81** (1959), 973–1032.
-/

public section

open LieAlgebra

namespace IsSl2Triple

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {h e f : L}

/-- An endomorphism of the Lie algebra that fixes the neutral element of an `sl₂` triple and
multiplies the nilpositive element by a unit `c` multiplies the third element by `c⁻¹`. -/
theorem apply_f_eq_of_apply_h_eq (t : IsSl2Triple h e f) (φ : L →ₗ⁅K⁆ L) (hh : φ h = h) {c : Kˣ}
    (he : φ e = (c : K) • e) : φ f = ((c⁻¹ : Kˣ) : K) • f := by
  have t' := (t.map φ (hh.symm ▸ t.h_ne_zero :)).rescale c⁻¹
  rw [hh, he, smul_smul, Units.inv_mul, one_smul, inv_inv] at t'
  nth_rw 2 [← t'.f_eq_of_isSl2Triple K t]
  rw [smul_smul, Units.inv_mul, one_smul]

variable {Γ : Type*} [Group Γ] (ρ : Representation K Γ L) [ρ.IsSemisimpleRepresentation]

/-- **The equivariant Jacobson–Morozov theorem.** Let a group `Γ` act semisimply and by Lie algebra
automorphisms on a finite-dimensional Lie algebra over a field of characteristic zero. If each
element of `Γ` multiplies the nilpositive element `e` of an `sl₂` triple by a scalar, then `e`
belongs to an `sl₂` triple whose neutral element is fixed by `Γ`. -/
theorem exists_isSl2Triple_forall_apply_h_eq (t : IsSl2Triple h e f)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) {c : Γ → Kˣ} (he : ∀ g, ρ g e = (c g : K) • e) :
    ∃ h' f', IsSl2Triple h' e f' ∧ ∀ g, ρ g h' = h' := by
  let U := LinearMap.ker (ad K L e) ⊓ LinearMap.range (ad K L e)
  have hbr (g : Γ) (x : L) : ⁅e, ρ g x⁆ = (((c g)⁻¹ : Kˣ) : K) • ρ g ⁅e, x⁆ := by
    rw [hρ, he, smul_lie, smul_smul, Units.inv_mul, one_smul]
  -- The subspace `U = ker (ad e) ⊓ [e, L]` is stable.
  have hU (g : Γ) : U ≤ U.comap (ρ g) := by
    rintro _ ⟨hx, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ad_apply] at hx
    refine ⟨?_, (c g : K) • ρ g y, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, ad_apply, hbr, hx, map_zero, smul_zero]
    · rw [ad_apply, lie_smul, hbr, smul_smul, Units.mul_inv, one_smul, ad_apply]
  -- The element `ρ g h` is again a neutral element for `e`, so `h` is fixed modulo `U`.
  have hh (g : Γ) : ρ g h - h ∈ U := by
    let φ : L →ₗ⁅K⁆ L := { ρ g with map_lie' := hρ g _ _ }
    have hφ (x : L) : φ x = ρ g x := rfl
    have t' := (t.map φ fun h0 ↦ t.h_ne_zero ((ρ.apply_bijective g).injective
      (h0.trans (map_zero _).symm))).rescale (c g)⁻¹
    rw [hφ, hφ, he, smul_smul, Units.inv_mul, one_smul] at t'
    exact (t.exists_isSl2Triple_iff_sub_mem (K := K)).1 ⟨_, t'⟩
  -- By semisimplicity, a fixed vector of `L / U` lifts to a fixed vector of `L`.
  let π : ρ.IntertwiningMap (ρ.quotient U hU) := ⟨U.mkQ, fun g ↦ rfl⟩
  have hπ : U.mkQ h ∈ LinearMap.range π.toLinearMap ⊓ (ρ.quotient U hU).invariants :=
    ⟨⟨h, rfl⟩, fun g ↦ (Submodule.Quotient.eq U).2 (hh g)⟩
  rw [← π.map_invariants_eq_range_inf_invariants] at hπ
  obtain ⟨h', hh', hπh⟩ := hπ
  obtain ⟨f', t'⟩ := (t.exists_isSl2Triple_iff_sub_mem (K := K)).2 ((Submodule.Quotient.eq U).1 hπh)
  exact ⟨h', f', t', hh'⟩

end IsSl2Triple
