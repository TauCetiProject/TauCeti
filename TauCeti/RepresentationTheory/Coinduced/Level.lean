/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Evaluation on character levels in coinduced representations

Let `φ : H →* G` and let `ρ` be a representation of `H` on `V`. A coinduced function satisfies
`f (φ h * g) = ρ h (f g)`. In the character weight space for a subgroup `K` it also satisfies
`f (g * k) = χ k • f g`. Thus its values at representatives of `φ(H) \ G / K` determine it.
Evaluation gives a linear injection into one copy of `V` for each double coset. Its image consists
of the arrays fixed at each representative by the combined left and right stabilizer action.
The finite-dimensional consequences are in
`TauCeti.RepresentationTheory.Coinduced.FiniteLevel`.

No topology, finiteness of stabilizers, or injectivity of `φ` is required. In particular the
result applies before imposing smoothness on coinduced functions, and hence to spaces of smooth
algebraic modular forms of character level.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6.
* [ShortProof]: grh-lean, https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`,
  `grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean`
  (`New.finite_levelSpace_smoothFormRep`). The finiteness statement follows this source;
  the proof here uses Mathlib's coinduction and the existing character weight spaces.
-/

public section

namespace Representation

section Evaluation

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G]
  [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) {K : Subgroup G} (χ : K →* R)
  (c : DoubleCoset.Quotient (φ.range : Set G) K → G)

/-- Evaluation of a coinduced function of character level at a family of double coset
representatives. This is injective when `c` represents every class. -/
def weightSpaceCoindEval :
    weightSpace ((coind φ ρ).comp K.subtype) χ →ₗ[R]
      (DoubleCoset.Quotient (φ.range : Set G) K → V) :=
  LinearMap.pi fun q ↦ (LinearMap.proj (c q)).comp
    ((coindV φ ρ).subtype.comp
      (weightSpace ((coind φ ρ).comp K.subtype) χ).subtype)

/-- Evaluation at `q` is the value of the underlying function at `c q`. -/
-- Evaluate before `MonoidHom.coe_range` normalizes the dependent double coset index type.
@[simp↓]
theorem weightSpaceCoindEval_apply
    (f : weightSpace ((coind φ ρ).comp K.subtype) χ)
    (q : DoubleCoset.Quotient (φ.range : Set G) K) :
    weightSpaceCoindEval ρ φ χ c f q = f.val.val (c q) := (rfl)

/-- Two coinduced functions of the same character level agree if they agree at representatives
of every double coset. -/
theorem weightSpace_coind_ext
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    {f g : weightSpace ((coind φ ρ).comp K.subtype) χ}
    (hfg : ∀ q, f.val.val (c q) = g.val.val (c q)) : f = g := by
  have hf := mem_weightSpace_coind_comp_subtype_iff.mp f.property
  have hg := mem_weightSpace_coind_comp_subtype_iff.mp g.property
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨a, ⟨h, rfl⟩, k, hk, hx⟩ :=
    DoubleCoset.eq.mp (hc (DoubleCoset.mk φ.range K x))
  rw [hx, hf ⟨k, hk⟩, hg ⟨k, hk⟩]
  rw [f.val.property, g.val.property, hfg]

/-- Evaluation on double coset representatives is injective on the character level of a
coinduced representation. -/
theorem weightSpaceCoindEval_injective
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q) :
    Function.Injective (weightSpaceCoindEval ρ φ χ c) := by
  intro f g hfg
  exact weightSpace_coind_ext ρ φ χ c hc fun q ↦ congrFun hfg q

/-- The extension formula on one class does not depend on the factorization if the value
is fixed by the stabilizer at the base point. -/
theorem smul_apply_eq_of_mul_eq {x : G} {v : V}
    (hv : ∀ (h : H) (k : K), φ h * x * k = x → χ k • ρ h v = v)
    {a b : H} {u w : K} (he : φ a * x * u = φ b * x * w) : χ u • ρ a v = χ w • ρ b v := by
  have hstab : φ (b⁻¹ * a) * x * (u * w⁻¹ : K) = x := by
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      _ = (φ b)⁻¹ * (φ a * x * u) * (w : G)⁻¹ := by group
      _ = x := by rw [he]; group
  have hk : χ w * χ (u * w⁻¹) = χ u := by
    rw [mul_comm, ← map_mul, inv_mul_cancel_right]
  simpa only [map_smul, smul_smul, hk, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    using congrArg (fun z ↦ χ w • ρ b z) (hv (b⁻¹ * a) (u * w⁻¹) hstab)

variable {c}

/-- An array of values at double-coset representatives comes from a form of character level
exactly when each value is fixed by the combined action of its left and right stabilizer. -/
theorem mem_range_weightSpaceCoindEval_iff
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    {m : DoubleCoset.Quotient (φ.range : Set G) K → V} :
    m ∈ Set.range (weightSpaceCoindEval ρ φ χ c) ↔
      ∀ q (h : H) (k : K), φ h * c q * k = c q → χ k • ρ h (m q) = m q := by
  constructor
  · rintro ⟨f, rfl⟩ q h k hstab
    have he := mem_weightSpace_coind_comp_subtype_iff.mp f.property k (φ h * c q)
    rw [hstab, (mem_coindV _ _ _).mp f.val.property] at he
    simpa only [weightSpaceCoindEval_apply] using he.symm
  · intro hm
    have exists_repr (g : G) :
        ∃ p : H × K, g = φ p.1 * c (DoubleCoset.mk φ.range K g) * p.2 := by
      obtain ⟨_, ⟨h, rfl⟩, k, hk, hg⟩ :=
        DoubleCoset.eq.mp (hc (DoubleCoset.mk φ.range K g))
      exact ⟨(h, ⟨k, hk⟩), hg⟩
    let F (g : G) := χ (exists_repr g).choose.2 •
      ρ (exists_repr g).choose.1 (m (DoubleCoset.mk φ.range K g))
    -- Compare two factorizations by applying the stabilizer relation at their common class.
    have heval (q) (h : H) (k : K) : F (φ h * c q * k) = χ k • ρ h (m q) := by
      let g := φ h * c q * k
      have hclass : DoubleCoset.mk φ.range K (c q) = DoubleCoset.mk φ.range K g :=
        DoubleCoset.eq.mpr ⟨φ h, ⟨h, rfl⟩, k, k.property, rfl⟩
      have hg : DoubleCoset.mk φ.range K g = q := hclass.symm.trans (hc q)
      let p := (exists_repr g).choose
      have hp : g = φ p.1 * c q * p.2 := hg ▸ (exists_repr g).choose_spec
      calc
        F g = χ p.2 • ρ p.1 (m q) := by simp only [F, p, hg]
        _ = χ k • ρ h (m q) := smul_apply_eq_of_mul_eq ρ φ χ (hm q) hp.symm
    have hF : F ∈ coindV φ ρ := by
      rw [mem_coindV]
      intro h g
      obtain ⟨⟨a, k⟩, hg⟩ := exists_repr g
      let q := DoubleCoset.mk φ.range K g
      have hg' : g = φ a * c q * k := hg
      rw [hg', heval, map_smul]
      simpa only [map_mul, mul_assoc, mul_apply_eq_comp] using heval q (h * a) k
    refine ⟨⟨⟨F, hF⟩, mem_weightSpace_coind_comp_subtype_iff.mpr fun k g ↦ ?_⟩, ?_⟩
    · obtain ⟨⟨a, u⟩, hg⟩ := exists_repr g
      let q := DoubleCoset.mk φ.range K g
      have hg' : g = φ a * c q * u := hg
      have hright : F (g * k) = χ k • F g := by
        rw [hg', heval]
        simpa only [Subgroup.coe_mul, mul_assoc, map_mul, mul_smul, mul_comm (χ u)] using
          heval q a (u * k)
      exact hright
    · funext q
      rw [weightSpaceCoindEval_apply]
      simpa only [map_one, one_mul, Subgroup.coe_one, mul_one, one_smul, one_apply_eq_self]
        using heval q 1 1

end Evaluation

end Representation
