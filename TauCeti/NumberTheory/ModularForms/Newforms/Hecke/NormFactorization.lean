/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Orbit
public import TauCeti.NumberTheory.ModularForms.Newforms.Hecke.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.RingTheory.Norm.Charpoly.Embeddings

/-!
# Norm factorization of Hecke characteristic polynomials

The characteristic polynomial of the Hecke operator `Tₙ` on the new part `S_k(N, χ)ⁿᵉʷ` of
`S_k(N, χ)` is `∏_f (X - aₙ(f))` over the newforms `f` of nebentypus `χ`
(`TauCeti.charpoly_heckeTCuspNewCharEnd`). Grouping the newforms into Galois orbits refines this
factorization over `ℂ` to one over the character field `ℚ(χ)`:

`charpoly(Tₙ | S_k(N, χ)ⁿᵉʷ) = ∏_[f] N_{K_f/ℚ(χ)}(X - aₙ(f))`,

the product running over the orbits of the automorphisms of `ℂ` fixing `ℚ(χ)`, where
`N_{K_f/ℚ(χ)}(X - aₙ(f))` is the characteristic polynomial over `ℚ(χ)` of multiplication by
`aₙ(f)` on the coefficient field `K_f`
(`TauCeti.charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul`). Over `ℚ`, take a set of
characters stable under the automorphisms of `ℂ`, such as the Galois orbit of a character. The
product of the characteristic polynomials of `Tₙ` on the spaces `S_k(N, ψ)ⁿᵉʷ`, for `ψ` in the set,
is the product of `N_{K_f/ℚ}(X - aₙ(f))` over the Galois orbits of the newforms with nebentypus in
the set (`TauCeti.prod_charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul`). A factor may
occur more than once, and is a power of a minimal polynomial when `aₙ(f)` does not generate `K_f`.

Both rest on `HeckeRing.GL2.Newform.prod_orbit_X_sub_C_eq_map_charpoly_lmul`: the conjugates of
`f` over a field `K` correspond to the `K`-embeddings of the field `L` generated over `K` by the
coefficients of `f`, so `∏_g (X - aₙ(g))` over the orbit of `f` is `∏_σ (X - σ (aₙ(f)))` over these
embeddings, which is the characteristic polynomial of multiplication by `aₙ(f)` on `L`
(`TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings`).

## Main results

* `HeckeRing.GL2.Newform.prod_orbit_X_sub_C_eq_map_charpoly_lmul`: the product of `X - aₙ(g)`
  over the orbit of `f` over `K` is `N_{L/K}(X - aₙ(f))`.
* `HeckeRing.GL2.Newform.prod_X_sub_C_eq_prod_map_charpoly_lmul`: over a set of newforms stable
  under the automorphisms of `ℂ`, the product of `X - aₙ(f)` is the product of
  `N_{K_f/ℚ}(X - aₙ(f))` over the Galois orbits.
* `TauCeti.charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul`: `charpoly(Tₙ | S_k(N, χ)ⁿᵉʷ)`
  is the product of `N_{K_f/ℚ(χ)}(X - aₙ(f))` over the orbits.
* `TauCeti.prod_charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul`: over a Galois-stable set
  of characters, the product of the `charpoly(Tₙ | S_k(N, ψ)ⁿᵉʷ)` is the product of
  `N_{K_f/ℚ}(X - aₙ(f))` over the Galois orbits.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §6.5.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, Proposition 2.6.
-/

public section

open Polynomial UpperHalfPlane TauCeti

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The norm of `X - aₙ(f)`.** Let `L` be the field generated over `K` by the coefficients of a
newform `f`. The product of `X - aₙ(g)` over the conjugates `g` of `f` over `K` is
`N_{L/K}(X - aₙ(f))`, the characteristic polynomial over `K` of multiplication by `aₙ(f)` on
`L`. -/
theorem prod_orbit_X_sub_C_eq_map_charpoly_lmul {K : Type*} [Field K] [Algebra K ℂ]
    (f : Newform N k) {L : IntermediateField K ℂ}
    (hL : L = IntermediateField.adjoin K
      (Set.range fun n : ℕ+ ↦ (qExpansion 1 f.toCuspForm).coeff n))
    [FiniteDimensional K L] [Fintype (MulAction.orbit (ℂ ≃ₐ[K] ℂ) f)] (n : ℕ+) :
    ∏ g : MulAction.orbit (ℂ ≃ₐ[K] ℂ) f, (X - C ((qExpansion 1 g.val.toCuspForm).coeff n)) =
      (Algebra.lmul K L ⟨_, coeff_mem_of_eq_adjoin f hL n⟩).charpoly.map (algebraMap K ℂ) := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K ℂ).injective).mpr inferInstance
  rw [TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings]
  exact Fintype.prod_equiv (orbitEquivAlgHom f hL) _ _ fun g ↦ by
    rw [qExpansion_coeff_eq_orbitEquivAlgHom f hL g n]

/-- **Norm factorization over `ℚ`.** Let `P` be a property of newforms preserved by the
automorphisms of `ℂ`, such as having its nebentypus in a given Galois orbit of characters. The
product of `X - aₙ(f)` over the newforms `f` of level `N` and weight `k` with `P` is the product of
`N_{K_f/ℚ}(X - aₙ(f))` over their Galois orbits, a factorization in `ℚ[X]`. -/
theorem prod_X_sub_C_eq_prod_map_charpoly_lmul {P : Newform N k → Prop}
    (hP : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k), P f → P (σ • f)) [Fintype {f // P f}]
    [Fintype {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) // P ω.out}] (n : ℕ+) :
    ∏ f : {f // P f}, (X - C ((qExpansion 1 f.val.toCuspForm).coeff n)) =
      ∏ ω : {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) // P ω.out},
        (Algebra.lmul ℚ (CoefficientField ω.val.out)
          ⟨_, coeff_mem_CoefficientField ω.val.out n⟩).charpoly.map (algebraMap ℚ ℂ) := by
  classical
  have := Fintype.ofFinite (Newform N k)
  -- a newform lies in the orbit of the representative of `ω` exactly when its orbit is `ω`
  have hmem (ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)) (f : Newform N k) :
      f ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) ω.out ↔ Quotient.mk'' f = ω := by
    rw [← MulAction.orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq',
      MulAction.orbitRel.Quotient.mem_orbit]
  -- the newforms with `P` in an orbit `ω` whose representative has `P` are those of its orbit
  have hfib (ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)) (hω : P ω.out)
      (f : Newform N k) : f ∈ ({f | P f} : Finset _).filter (Quotient.mk'' · = ω) ↔
        f ∈ MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) ω.out := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ (hmem ω f).mpr h.2, fun h ↦ ⟨?_, (hmem ω f).mp h⟩⟩
    obtain ⟨σ, rfl⟩ := h
    exact hP σ _ hω
  refine Eq.trans ?_ (Finset.prod_subtype (p := fun ω ↦ P ω.out) {ω | P ω.out} (by simp)
    fun ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) ↦
      (Algebra.lmul ℚ (CoefficientField ω.out)
        ⟨_, coeff_mem_CoefficientField ω.out n⟩).charpoly.map (algebraMap ℚ ℂ))
  rw [← Finset.prod_subtype (p := P) {f | P f} (by simp)
      fun f ↦ X - C ((qExpansion 1 f.toCuspForm).coeff n),
    ← Finset.prod_fiberwise_of_maps_to (t := {ω | P ω.out})
      (g := (Quotient.mk'' : _ → MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k)))
      fun f hf ↦ ?_]
  · refine Finset.prod_congr rfl fun ω hω ↦ ?_
    have := Fintype.ofFinite (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) ω.out)
    rw [← prod_orbit_X_sub_C_eq_map_charpoly_lmul ω.out (CoefficientField_def ω.out)]
    exact Finset.prod_subtype _ (hfib ω (by simpa using hω)) _
  -- the representative of the orbit of a newform with `P` has `P`
  · obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_symm.mp ((hmem (Quotient.mk'' f) f).mpr rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hσ ▸ hP σ f hf

end HeckeRing.GL2.Newform

namespace TauCeti

open HeckeRing.GL2 HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Norm factorization of Hecke characteristic polynomials** (Diamond–Shurman §6.5). The
characteristic polynomial of `Tₙ` on `S_k(N, χ)ⁿᵉʷ` is the product of `N_{K_f/ℚ(χ)}(X - aₙ(f))`
over the orbits of the newforms `f` of nebentypus `χ` under the automorphisms of `ℂ` fixing the
character field `ℚ(χ)`, a factorization in `ℚ(χ)[X]`. -/
theorem charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul {χ : (ZMod N)ˣ →* ℂˣ}
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[CharacterField χ] ℂ)
      {f : Newform N k // f.χ = χ})] (n : ℕ+) :
    (heckeTCuspNewCharEnd k χ n).charpoly =
      ∏ ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[CharacterField χ] ℂ) {f : Newform N k // f.χ = χ},
        (Algebra.lmul (CharacterField χ) (IntermediateField.extendScalars
          (CharacterField_le_CoefficientField_of_χ_eq ω.out.val ω.out.property))
          ⟨_, coeff_mem_CoefficientField ω.out.val n⟩).charpoly.map
            (algebraMap (CharacterField χ) ℂ) := by
  classical
  have := Fintype.ofFinite {f : Newform N k // f.χ = χ}
  rw [charpoly_heckeTCuspNewCharEnd, ← Fintype.prod_fiberwise
    (Quotient.mk'' : _ → MulAction.orbitRel.Quotient (ℂ ≃ₐ[CharacterField χ] ℂ) _)]
  refine Finset.prod_congr rfl fun ω _ ↦ ?_
  have := Fintype.ofFinite (MulAction.orbit (ℂ ≃ₐ[CharacterField χ] ℂ) ω.out.val)
  rw [← prod_orbit_X_sub_C_eq_map_charpoly_lmul ω.out.val
    (extendScalars_CoefficientField_eq_adjoin ω.out.val ω.out.property)]
  -- the fibre of `ω` is the orbit of its representative, viewed among all newforms
  have hmem (f : {f : Newform N k // f.χ = χ}) :
      f ∈ MulAction.orbit (ℂ ≃ₐ[CharacterField χ] ℂ) ω.out ↔ Quotient.mk'' f = ω := by
    rw [← MulAction.orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq',
      MulAction.orbitRel.Quotient.mem_orbit]
  refine Finset.prod_bij (fun a _ ↦ ⟨a.val.val, MulAction.mem_orbit_iff.mpr ⟨_, congrArg
      Subtype.val (MulAction.mem_orbit_iff.mp ((hmem a.val).mpr a.property)).choose_spec⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext_iff.mp h :)))
    (fun g _ ↦ ?_) fun _ _ ↦ rfl
  obtain ⟨_, σ, rfl⟩ := g
  exact ⟨⟨σ • ω.out, (hmem _).mp (MulAction.mem_orbit _ σ)⟩, Finset.mem_univ _, rfl⟩

/-- **Norm factorization over `ℚ` on a character orbit** (Diamond–Shurman §6.5). Let `s` be a set
of characters stable under the automorphisms of `ℂ`, such as the Galois orbit of a character. The
product of the characteristic polynomials of `Tₙ` on `S_k(N, ψ)ⁿᵉʷ` over `ψ ∈ s` is the product of
`N_{K_f/ℚ}(X - aₙ(f))` over the Galois orbits of the newforms `f` with nebentypus in `s`, a
factorization in `ℚ[X]`. -/
theorem prod_charpoly_heckeTCuspNewCharEnd_eq_prod_map_charpoly_lmul
    (s : Finset ((ZMod N)ˣ →* ℂˣ))
    (hs : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ ψ ∈ s, (Units.map (σ : ℂ →* ℂ)).comp ψ ∈ s)
    [Fintype {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) // ω.out.χ ∈ s}]
    (n : ℕ+) :
    ∏ ψ ∈ s, (heckeTCuspNewCharEnd k ψ n).charpoly =
      ∏ ω : {ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) // ω.out.χ ∈ s},
        (Algebra.lmul ℚ (CoefficientField ω.val.out)
          ⟨_, coeff_mem_CoefficientField ω.val.out n⟩).charpoly.map (algebraMap ℚ ℂ) := by
  classical
  have := Fintype.ofFinite (Newform N k)
  refine Eq.trans ?_ (prod_X_sub_C_eq_prod_map_charpoly_lmul (P := fun f ↦ f.χ ∈ s)
    (fun σ f hf ↦ by rw [χ_smul]; exact hs σ _ hf) n)
  rw [← Finset.prod_subtype (p := fun f : Newform N k ↦ f.χ ∈ s) {f | f.χ ∈ s} (by simp)
      fun f ↦ X - C ((qExpansion 1 f.toCuspForm).coeff n),
    ← Finset.prod_fiberwise_of_maps_to (t := s) (g := fun f : Newform N k ↦ f.χ) (by simp)]
  refine Finset.prod_congr rfl fun ψ hψ ↦ ?_
  rw [charpoly_heckeTCuspNewCharEnd]
  refine (Finset.prod_subtype (p := fun f : Newform N k ↦ f.χ = ψ) _ (fun f ↦ ?_)
    fun f ↦ X - C ((qExpansion 1 f.toCuspForm).coeff n)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h ↦ ⟨h ▸ hψ, h⟩⟩

end TauCeti
