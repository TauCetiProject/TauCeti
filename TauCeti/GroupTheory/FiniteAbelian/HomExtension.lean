/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Extending homomorphisms from a subgroup of finite index of a commutative group

Let `H` be a subgroup of finite index of a commutative group `G`, and `φ : H →* M` a homomorphism
to a commutative group. If `φ` extends to `G`, then `φ (g ^ n)` is an `n`-th power in `M` whenever
`g ∈ G` satisfies `g ^ n ∈ H`. This necessary condition is also sufficient.

By the structure theorem, `G ⧸ H` is a product of cyclic groups of orders `n i`. Lift generators of
the factors to elements `b i` of `G`, and choose `m i ∈ M` with `m i ^ n i = φ (b i ^ n i)`. The
group `G` is a quotient of `H × ℤ ^ ι` through the `b i`, and the homomorphism `H × ℤ ^ ι →* M`
given by `φ` and the `m i` is trivial on the kernel.

## Main results

* `MonoidHom.exists_domRestrict_eq_iff`: a homomorphism on a subgroup `H` of finite index of a
  commutative group `G` extends to `G` if and only if it maps `g ^ n ∈ H` to an `n`-th power, for
  all `g ∈ G` and `n`.
-/

public section

namespace MonoidHom

variable {G M : Type*} [CommGroup G] [CommGroup M] {H : Subgroup G}

/-- Lifts to `G` of a basis of the finite commutative group `G ⧸ H`: elements `b i` of `G` that
generate `G` together with `H`, with `b i ^ n i ∈ H`, such that a product of powers of the `b i`
lies in `H` only if the `i`-th exponent is a multiple of `n i`, for all `i`. -/
private theorem exists_lifts_basis_quotient (H : Subgroup G) [Finite (G ⧸ H)] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (b : ι → G), (∀ i, b i ^ n i ∈ H) ∧
      (∀ g : G, ∃ (x : H) (k : ι → ℤ), x * ∏ i, b i ^ k i = g) ∧
      ∀ k : ι → ℤ, ∏ i, b i ^ k i ∈ H → ∀ i, (n i : ℤ) ∣ k i := by
  classical
  obtain ⟨ι, _, n, -, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (G ⧸ H)
  choose b hb using fun i ↦
    QuotientGroup.mk_surjective (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1)))
  -- The `i`-th coordinate of the class of a product of powers of the `b i` is the `i`-th exponent.
  have he (k : ι → ℤ) (i : ι) : e (QuotientGroup.mk (∏ i, b i ^ k i)) i =
      .ofAdd (k i : ZMod (n i)) := by
    rw [QuotientGroup.mk_prod, map_prod, Finset.prod_apply, Finset.prod_eq_single i]
    · rw [QuotientGroup.mk_zpow, map_zpow, hb, e.apply_symm_apply, Pi.pow_apply,
        Pi.mulSingle_eq_same, ← ofAdd_zsmul, zsmul_one]
    · intro j _ hj
      rw [QuotientGroup.mk_zpow, map_zpow, hb, e.apply_symm_apply, Pi.pow_apply,
        Pi.mulSingle_eq_of_ne hj.symm, one_zpow]
    · simp
  refine ⟨ι, inferInstance, n, b, fun i ↦ ?_, fun g ↦ ?_, fun k hk i ↦ ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hb, ← map_pow, ← Pi.mulSingle_pow,
      ← ofAdd_nsmul]
    simp
  · choose k hk using fun i ↦ ZMod.intCast_surjective (e (QuotientGroup.mk g) i).toAdd
    have hg : (QuotientGroup.mk (∏ i, b i ^ k i) : G ⧸ H) = QuotientGroup.mk g :=
      e.injective <| funext fun i ↦ by rw [he, hk, ofAdd_toAdd]
    exact ⟨⟨_, QuotientGroup.eq.mp hg⟩, k, inv_mul_cancel_comm _ _⟩
  · have := he k i
    rw [(QuotientGroup.eq_one_iff _).mpr hk, map_one, Pi.one_apply, eq_comm, ofAdd_eq_one] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

/-- **Extension of homomorphisms from a subgroup of finite index.** Let `H` be a subgroup of finite
index of a commutative group `G`. A homomorphism `φ` from `H` to a commutative group `M` extends to
`G` if and only if `φ (g ^ n)` is an `n`-th power in `M` for all `g ∈ G` and `n` with
`g ^ n ∈ H`. -/
theorem exists_domRestrict_eq_iff [Finite (G ⧸ H)] (φ : H →* M) :
    (∃ ψ : G →* M, ψ.domRestrict H = φ) ↔
      ∀ (n : ℕ) (g : G) (hg : g ^ n ∈ H), ∃ m : M, m ^ n = φ ⟨g ^ n, hg⟩ := by
  refine ⟨fun ⟨ψ, hψ⟩ n g hg ↦ ⟨ψ g, by rw [← hψ, domRestrict_apply, map_pow]⟩, fun h ↦ ?_⟩
  obtain ⟨ι, _, n, b, hbH, hgen, hdvd⟩ := exists_lifts_basis_quotient H
  choose m hm using fun i ↦ h (n i) (b i) (hbH i)
  -- The homomorphisms from `H × ℤ ^ ι` to `G` and to `M` given by the `b i` and by the `m i`.
  let π : H × (ι → Multiplicative ℤ) →* G := H.subtype.coprod
    (∏ i, (zpowersHom G (b i)).comp (Pi.evalMonoidHom _ i))
  let θ : H × (ι → Multiplicative ℤ) →* M := φ.coprod
    (∏ i, (zpowersHom M (m i)).comp (Pi.evalMonoidHom _ i))
  have hπ (x) (k : ι → Multiplicative ℤ) : π (x, k) = x * ∏ i, b i ^ (k i).toAdd := by
    simp [π, prod_apply]
  have hθ (x) (k : ι → Multiplicative ℤ) : θ (x, k) = φ x * ∏ i, m i ^ (k i).toAdd := by
    simp [θ, prod_apply]
  have hsurj : Function.Surjective π := fun g ↦ by
    obtain ⟨x, k, rfl⟩ := hgen g
    exact ⟨(x, fun i ↦ .ofAdd (k i)), by simp [hπ]⟩
  have hker : π.ker ≤ θ.ker := by
    rintro ⟨x, k⟩ hx
    rw [mem_ker] at hx ⊢
    rw [hπ] at hx
    choose l hl using hdvd (fun i ↦ (k i).toAdd)
      (eq_inv_of_mul_eq_one_right hx ▸ inv_mem x.property)
    have hxl : x * ∏ i, (⟨b i ^ n i, hbH i⟩ : H) ^ l i = 1 :=
      Subtype.ext (by simpa [hl, zpow_mul] using hx)
    rw [hθ, ← map_one φ, ← hxl, map_mul, map_prod]
    simp [hl, zpow_mul, hm]
  refine ⟨π.liftOfSurjective hsurj ⟨θ, hker⟩, ext fun x ↦ ?_⟩
  have h₁ : π (x, 1) = x := by simp [hπ]
  have h₂ : θ (x, 1) = φ x := by simp [hθ]
  rw [domRestrict_apply, ← h₁, ← h₂]
  exact liftOfRightInverse_comp_apply _ _ _ _ _

end MonoidHom
