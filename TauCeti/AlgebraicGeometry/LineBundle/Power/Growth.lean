/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-!
# Growth of the sections of tensor powers of a line bundle

Let `L` be an invertible sheaf on a quasi-compact quasi-separated scheme `X`, and `s` a global
section of `L` with nonvanishing locus `X_s`. Every regular function `t` on `X_s` extends to a
global section of `Lⁿ` after multiplication by `sⁿ`, for all large `n`
(`AlgebraicGeometry.Scheme.Modules.eventually_exists_map_eq_smul_tensorPowSection`). Since the
product of sections of tensor powers restricts to the product of the restrictions, one bound `e`
serves all the monomials in finitely many functions `xᵢ` on `X_s`: the function `∏ᵢ xᵢ^{αᵢ}`
extends after multiplication by `sⁿ` as soon as `n ≥ e ∑ᵢ αᵢ`
(`AlgebraicGeometry.Scheme.Modules.exists_forall_exists_map_eq_prod_pow_smul_tensorPowSection`).

If the `xᵢ` are algebraically independent over a ring `k` over which `X` lies, the extensions of
the monomials are linearly independent over `k`, since multiplication by `sⁿ` is injective on the
functions on `X_s`. For `|ι|` algebraically independent functions this gives `(D + 1)^{|ι|}`
linearly independent global sections of `Lⁿ` as soon as `n ≥ e |ι| D`
(`AlgebraicGeometry.Scheme.Modules.exists_linearIndependent_tensorPow_of_algebraicIndependent`).
When `X_s` is affine of Krull dimension `d`, there are `d` algebraically independent functions on
it, so the dimension of `Γ(X, Lⁿ)` grows at least like `nᵈ`; this is the lower bound behind the
positivity of the top self-intersection number of an ample line bundle.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_forall_exists_map_eq_prod_pow_smul_tensorPowSection`:
  monomials in functions on `X_s` extend after multiplication by a power of `s` that is linear in
  their degree.
* `AlgebraicGeometry.Scheme.Modules.exists_linearIndependent_tensorPow_of_algebraicIndependent`:
  `|ι|` algebraically independent functions on `X_s` give `(D + 1)^{|ι|}` linearly independent
  global sections of `Lⁿ` whenever `n ≥ e |ι| D`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Lemma II.5.14.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Springer, 2004, Example 1.2.33 and the proof
  of Theorem 1.2.23.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace TauCeti

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} {L : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- The function `f` on the nonvanishing locus `X_s` of a global section `s` of `L` extends after
multiplication by `sⁿ`: some global section of `Lⁿ` restricts to `f • sⁿ` on `X_s`. -/
private def Extends (s : Γ(L, ⊤)) (n : ℕ) (f : Γ(X, L.nonvanishingLocus s)) : Prop :=
  ∃ σ : Γ(tensorPow L n, ⊤),
    (tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op σ =
      f • tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n

private theorem extends_one (s : Γ(L, ⊤)) (n : ℕ) : Extends s n 1 :=
  ⟨tensorPowSection s n, by rw [map_tensorPowSection, one_smul]⟩

private theorem Extends.mul {s : Γ(L, ⊤)} {a b : ℕ} {f g : Γ(X, L.nonvanishingLocus s)}
    (hf : Extends s a f) (hg : Extends s b g) : Extends s (b + a) (f * g) := by
  obtain ⟨σ, hσ⟩ := hf
  obtain ⟨τ, hτ⟩ := hg
  exact ⟨mulTensorPowSections σ τ, by
    rw [map_mulTensorPowSections, hσ, hτ, mulTensorPowSections_smul_tensorPowSection]⟩

private theorem Extends.mono {s : Γ(L, ⊤)} {a n : ℕ} {f : Γ(X, L.nonvanishingLocus s)}
    (hf : Extends s a f) (h : a ≤ n) : Extends s n f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [one_mul] using (extends_one s c).mul hf

private theorem Extends.pow {s : Γ(L, ⊤)} {a : ℕ} {f : Γ(X, L.nonvanishingLocus s)}
    (hf : Extends s a f) (m : ℕ) : Extends s (a * m) (f ^ m) := by
  induction m with
  | zero => simpa only [mul_zero, pow_zero] using extends_one s 0
  | succ m ih => simpa only [pow_succ, mul_add, mul_one, add_comm] using ih.mul hf

private theorem extends_prod {s : Γ(L, ⊤)} {ι : Type*} (t : Finset ι) {a : ι → ℕ}
    {f : ι → Γ(X, L.nonvanishingLocus s)} (h : ∀ i ∈ t, Extends s (a i) (f i)) :
    Extends s (∑ i ∈ t, a i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using extends_one s 0
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, add_comm]
    exact (h i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Monomials extend after multiplication by a power of the section linear in their degree.**
Let `s` be a global section of an invertible sheaf `L` on a quasi-compact quasi-separated scheme
`X`, and `x` a finite family of functions on the nonvanishing locus `X_s`. There is `e > 0` such
that for every multi-exponent `α` and every `n ≥ e ∑ᵢ αᵢ`, some global section of `Lⁿ` restricts on
`X_s` to `(∏ᵢ xᵢ^{αᵢ}) • sⁿ`. -/
theorem exists_forall_exists_map_eq_prod_pow_smul_tensorPowSection [CompactSpace X]
    [QuasiSeparatedSpace X] (s : Γ(L, ⊤)) {ι : Type*} [Finite ι]
    (x : ι → Γ(X, L.nonvanishingLocus s)) :
    ∃ e : ℕ, 0 < e ∧ ∀ (α : ι →₀ ℕ) (n : ℕ), e * α.degree ≤ n →
      ∃ σ : Γ(tensorPow L n, ⊤),
        (tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op σ =
          (α.prod fun i m ↦ x i ^ m) •
            tensorPowSection (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) n := by
  -- Each `xᵢ` extends after multiplication by `sⁿ` for all large `n`, hence for a common `n`.
  have hext := Filter.eventually_all.mpr fun i ↦
    eventually_exists_map_eq_smul_tensorPowSection (U := ⊤) (by simpa using isCompact_univ)
      (by simpa using isQuasiSeparated_univ) s (x i)
  obtain ⟨e, he⟩ := Filter.eventually_atTop.mp hext
  refine ⟨e + 1, e.succ_pos, fun α n hn ↦ ?_⟩
  have hx (i : ι) : Extends s (e + 1) (x i) := he (e + 1) e.le_succ i
  refine Extends.mono (extends_prod α.support fun i _ ↦ (hx i).pow (α i)) ?_
  rwa [← Finset.mul_sum]

attribute [local instance] Scheme.algebraOfOver

/-- **Algebraically independent functions on `X_s` give many independent sections of `Lⁿ`.** Let
`s` be a global section of an invertible sheaf `L` on a quasi-compact quasi-separated scheme `X`
over a ring `k`, and `x` a finite family of functions on the nonvanishing locus `X_s`, algebraically
independent over `k`. There is `e > 0` such that for all `D` and all `n ≥ e |ι| D`, the global
sections of `Lⁿ` contain a family indexed by the multi-exponents `α : ι → Fin (D + 1)`, linearly
independent over `k`: extensions of `(∏ᵢ xᵢ^{αᵢ}) • sⁿ`. -/
theorem exists_linearIndependent_tensorPow_of_algebraicIndependent (k : Type u) [CommRing k]
    [X.Over (Spec (.of k))] [CompactSpace X] [QuasiSeparatedSpace X] (s : Γ(L, ⊤))
    {ι : Type*} [Fintype ι] {x : ι → Γ(X, L.nonvanishingLocus s)} (hx : AlgebraicIndependent k x) :
    ∃ e : ℕ, 0 < e ∧ ∀ D n : ℕ, e * Fintype.card ι * D ≤ n →
      ∃ σ : (ι → Fin (D + 1)) → Γ(tensorPow L n, ⊤), LinearIndependent k σ := by
  classical
  obtain ⟨e, he, H⟩ := exists_forall_exists_map_eq_prod_pow_smul_tensorPowSection s x
  refine ⟨e, he, fun D n hn ↦ ?_⟩
  -- The exponents `α : ι → Fin (D + 1)` as monomials, of degree at most `|ι| D`.
  let m (α : ι → Fin (D + 1)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ α i
  have hm : Function.Injective m := fun α β h ↦ funext fun i ↦
    Fin.ext (congrFun (congrArg (⇑) h) i)
  have hdeg (α : ι → Fin (D + 1)) : e * (m α).degree ≤ n := by
    refine le_trans (Nat.mul_le_mul_left e ?_) (by rwa [← mul_assoc])
    rw [Finsupp.degree_eq_sum]
    simpa [m] using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (α i : ℕ)) D
      fun i _ ↦ Nat.lt_succ_iff.mp (α i).isLt
  choose σ hσ using fun α ↦ H (m α) n (hdeg α)
  refine ⟨σ, ?_⟩
  -- The monomials in `x` are linearly independent over `k`.
  have hmon : LinearIndependent k fun α ↦ ((m α).prod fun i j ↦ x i ^ j) := by
    convert ((MvPolynomial.basisMonomials ι k).linearIndependent.comp m hm).map'
      (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr hx) using 1
    funext α
    simp [MvPolynomial.aeval_monomial]
  rw [Fintype.linearIndependent_iff] at hmon ⊢
  intro g hg
  refine hmon g ?_
  -- Restricted to `X_s`, the relation becomes `(∑ α, g α • xᵅ) • sⁿ = 0`.
  have halg (c : k) : X.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op
      (baseRingToGlobalSections k X c) = algebraMap k Γ(X, L.nonvanishingLocus s) c := by
    rw [algebraMap_eq_baseRingToStructurePresheaf_app, baseRingToStructurePresheaf_app]
    rfl
  have hres := congrArg ((tensorPow L n).presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op) hg
  simp only [map_sum, map_zero, base_smul_globalSections, map_smul, hσ, halg, smul_smul,
    ← Finset.sum_smul] at hres
  -- Multiplication by `sⁿ` is injective on the functions on `X_s`.
  have hs : L.nonvanishingLocus s ≤
      L.nonvanishingLocus (L.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op s) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl le_rfl
  have hinj := (bijective_smul_tensorPowSection _ (fun W i ↦ by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff _ (𝟙 _)).mp hs W i) n _
      (𝟙 _)).1
  refine hinj ?_
  simpa only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, zero_smul,
    Algebra.smul_def] using hres

end

end AlgebraicGeometry.Scheme.Modules
