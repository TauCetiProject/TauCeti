/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump

/-!
# Extension of scalars and scalar cyclotomic actions for Hodge–Tate jumps

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we establish two invariance and
computation results for Hodge–Tate weight spaces `hodgeTateMaps j ρ γ u` and jumps
`hodgeTateJump j ρ γ u`:

* `PadicComplex.mem_hodgeTateMaps_of_span`: if every scalar `γ r` is eventually fixed by `j g`
  near `1`, then checking the weight-`u` Hodge–Tate relation on a spanning set suffices for
  membership in `hodgeTateMaps j ρ γ u`.
* `PadicComplex.hodgeTateMaps.baseChangeEquiv`: pulling back along a `φ`-semilinear map
  `h : T →ₛₗ[φ] T'` carrying an `R`-basis `b` to an `R'`-basis `b'` (with compatible scalar maps
  `γ = γ'.comp φ` witnessed by `[RingHomCompTriple φ γ' γ]`, eventually fixed scalars `γ' r`, and
  pointwise eventual equivariance near `1`) is a `PadicAlgCl p`-linear equivalence
  `hodgeTateMaps j ρ' γ' u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u`.
* `PadicComplex.hodgeTateJump_baseChange` and `PadicComplex.hasHodgeTateJumps_baseChange`:
  invariance of Hodge–Tate jumps and jump multisets under extension of scalars.
* `PadicComplex.hasHodgeTateJumps_of_cyclotomic`: if `T` has a finite `R`-basis `b`, every scalar
  `γ r` is eventually fixed near `1`, and `ρ g x = a g • x` near `1` with
  `γ (a g) = twist c (j g).toRingEquiv`, then the multiset of Hodge–Tate jumps is
  `Multiset.replicate (Fintype.card ι) (-c)`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
* Adapted and generalized from `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):
  `New.Period.jump_baseChange`, `New.Period.hasJumps_of_cyclotomicGp_zpow`.
-/

public section

open Topology Filter Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- Evaluating a `γ`-semilinear map `T →ₛₗ[γ] ℂ_[p]` on an `R`-basis `b : Basis ι R T` gives a
`ℂ_[p]`-linear equivalence `(T →ₛₗ[γ] ℂ_[p]) ≃ₗ[ℂ_[p]] (ι → ℂ_[p])`. -/
noncomputable def semilinearEquivFun {ι : Type*} (b : Basis ι R T) (γ : R →+* ℂ_[p]) :
    (T →ₛₗ[γ] ℂ_[p]) ≃ₗ[ℂ_[p]] (ι → ℂ_[p]) where
  toFun f i := f (b i)
  invFun v :=
    { toFun := fun x ↦ (b.repr x).sum fun i r ↦ γ r * v i
      map_add' := fun x y ↦ by
        rw [map_add,
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul])]
      map_smul' := fun r x ↦ by
        rw [map_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp), smul_eq_mul, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun i _ ↦ ?_
        rw [smul_eq_mul, map_mul, mul_assoc] }
  left_inv f := b.ext fun i ↦ by
    simp [Finsupp.sum_single_index]
  right_inv v := funext fun i ↦ by
    simp [Finsupp.sum_single_index]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem semilinearEquivFun_apply {ι : Type*} (b : Basis ι R T) (γ : R →+* ℂ_[p])
    (f : T →ₛₗ[γ] ℂ_[p]) (i : ι) :
    semilinearEquivFun b γ f i = f (b i) := by
  rfl

@[simp]
theorem semilinearEquivFun_symm_apply_basis {ι : Type*} (b : Basis ι R T) (γ : R →+* ℂ_[p])
    (v : ι → ℂ_[p]) (i : ι) :
    (semilinearEquivFun b γ).symm v (b i) = v i := by
  simpa only [semilinearEquivFun_apply] using
    congrFun ((semilinearEquivFun b γ).apply_symm_apply v) i

/-- If every scalar `γ r` is eventually fixed by `j g` near `1` and a `γ`-semilinear map
`f : T →ₛₗ[γ] ℂ_[p]` satisfies the weight-`u` Hodge–Tate equation on a spanning set `s` of `T`,
then `f ∈ hodgeTateMaps j ρ γ u`. -/
theorem mem_hodgeTateMaps_of_span {s : Set T} (hs : Submodule.span R s = ⊤)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r) {u : ℤ} {f : T →ₛₗ[γ] ℂ_[p]}
    (hf : ∀ x ∈ s, ∀ᶠ g in comap j (𝓝 1),
      f (ρ g x) = twist (-u) (j g).toRingEquiv * j g • f x) :
    f ∈ hodgeTateMaps j ρ γ u := by
  refine mem_hodgeTateMaps.mpr fun x ↦ ?_
  have hx : x ∈ Submodule.span R s := hs ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy ↦ hf y hy) (by simp) (fun y z _ _ hy hz ↦ ?_)
    (fun r y _ hy ↦ ?_) hx
  · filter_upwards [hy, hz] with g hgy hgz
    simp [hgy, hgz, mul_add]
  · filter_upwards [hy, hγ r] with g hgy hgr
    simp only [map_smul, map_smulₛₗ, smul_eq_mul, smul_mul', hgy, hgr]
    ring

section BaseChange

variable {R' T' ι : Type*} [CommSemiring R'] [AddCommMonoid T'] [Module R' T']
  {ρ' : Representation R' Γ T'} {γ' : R' →+* ℂ_[p]} {φ : R →+* R'}

/-- Extension of scalars for Hodge–Tate weight spaces: if `h : T →ₛₗ[φ] T'` carries an `R`-basis
`b` of `T` to an `R'`-basis `b'` of `T'`, with compatible scalar maps `γ = γ'.comp φ`
(`[RingHomCompTriple φ γ' γ]`), eventually fixed scalars `γ' r`, and pointwise eventual
equivariance `h (ρ g x) = ρ' g (h x)` near `1`, then `hodgeTateMaps.pull u h hh` is a
`PadicAlgCl p`-linear equivalence from `hodgeTateMaps j ρ' γ' u` to `hodgeTateMaps j ρ γ u`. -/
noncomputable def hodgeTateMaps.baseChangeEquiv [RingHomCompTriple φ γ' γ] (u : ℤ)
    (h : T →ₛₗ[φ] T') (b : Basis ι R T) (b' : Basis ι R' T') (hb : ∀ i, h (b i) = b' i)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateMaps j ρ' γ' u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ γ u := by
  refine LinearEquiv.ofBijective (hodgeTateMaps.pull u h hh) ⟨fun f₁ f₂ hEq ↦ ?_, fun f ↦ ?_⟩
  · refine Subtype.ext (b'.ext fun i ↦ ?_)
    have hval := congrArg (fun g : hodgeTateMaps j ρ γ u ↦ g.val (b i)) hEq
    simpa only [hodgeTateMaps.pull_apply, LinearMap.comp_apply, hb] using hval
  · let F : T' →ₛₗ[γ'] ℂ_[p] := (semilinearEquivFun b' γ').symm fun i ↦ f.val (b i)
    have hFc : F.comp h = f.val := b.ext fun i ↦ by
      simp [F, hb]
    have hFmem : F ∈ hodgeTateMaps j ρ' γ' u := by
      refine mem_hodgeTateMaps_of_span b'.span_eq hγ' ?_
      rintro _ ⟨i, rfl⟩
      filter_upwards [hh (b i), (mem_hodgeTateMaps.mp f.property) (b i)] with g h_eq hw
      have hFbi : F (b' i) = f.val (b i) := semilinearEquivFun_symm_apply_basis b' γ' _ i
      have hFrho : F (ρ' g (b' i)) = f.val (ρ g (b i)) := by
        rw [← hb i, ← h_eq, ← LinearMap.comp_apply (f := F), hFc]
      simpa only [hFbi, hFrho] using hw
    exact ⟨⟨F, hFmem⟩, Subtype.ext ((hodgeTateMaps.pull_apply u h hh ⟨F, hFmem⟩).trans hFc)⟩

@[simp]
theorem hodgeTateMaps.baseChangeEquiv_apply [RingHomCompTriple φ γ' γ] (u : ℤ)
    (h : T →ₛₗ[φ] T') (b : Basis ι R T) (b' : Basis ι R' T') (hb : ∀ i, h (b i) = b' i)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x))
    (f : hodgeTateMaps j ρ' γ' u) :
    ((hodgeTateMaps.baseChangeEquiv u h b b' hb hγ' hh f : hodgeTateMaps j ρ γ u) :
      T →ₛₗ[γ] ℂ_[p]) = f.val.comp h :=
  hodgeTateMaps.pull_apply u h hh f

/-- Extension of scalars preserves Hodge–Tate jumps: under the hypotheses of
`hodgeTateMaps.baseChangeEquiv`, `hodgeTateJump j ρ' γ' u = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_baseChange [RingHomCompTriple φ γ' γ] (u : ℤ)
    (h : T →ₛₗ[φ] T') (b : Basis ι R T) (b' : Basis ι R' T') (hb : ∀ i, h (b i) = b' i)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) :
    hodgeTateJump j ρ' γ' u = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.baseChangeEquiv u h b b' hb hγ' hh).finrank_eq

/-- Extension of scalars preserves the Hodge–Tate jump multiset predicate `HasHodgeTateJumps`. -/
theorem hasHodgeTateJumps_baseChange [RingHomCompTriple φ γ' γ]
    (h : T →ₛₗ[φ] T') (b : Basis ι R T) (b' : Basis ι R' T') (hb : ∀ i, h (b i) = b' i)
    (hγ' : ∀ r : R', ∀ᶠ g in comap j (𝓝 1), j g • γ' r = γ' r)
    (hh : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), h (ρ g x) = ρ' g (h x)) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ' J ↔ HasHodgeTateJumps j ρ γ J := by
  simp only [hasHodgeTateJumps_iff, hodgeTateJump_baseChange _ h b b' hb hγ' hh]

end BaseChange

section Cyclotomic

/-- If `Set.range j ∈ 𝓝 1`, `T` has a finite `R`-basis `b : Basis ι R T`, every scalar `γ r` is
eventually fixed by `j g` near `1`, and `Γ` acts on `T` near `1` through a scalar `a : Γ → R` with
`γ (a g) = twist c (j g).toRingEquiv`, then the multiset of Hodge–Tate jumps of `ρ` at `γ` is
`Multiset.replicate (Fintype.card ι) (-c)`. -/
theorem hasHodgeTateJumps_of_cyclotomic {ι : Type*} [Fintype ι] (hj : Set.range j ∈ 𝓝 1)
    (b : Basis ι R T) (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a g • x) :
    HasHodgeTateJumps j ρ γ (Multiset.replicate (Fintype.card ι) (-c)) := by
  classical
  let e : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) := Basis.ofEquivFun (semilinearEquivFun b γ)
  have he_mem (i : ι) : e i ∈ hodgeTateMaps j ρ γ (-c) := by
    refine mem_hodgeTateMaps_of_span b.span_eq hγ ?_
    rintro _ ⟨l, rfl⟩
    filter_upwards [h_char, h_act (b l)] with g hcg hal
    have hval : e i (b l) = if i = l then 1 else 0 := by
      have h1 : semilinearEquivFun b γ (e i) l = Pi.single (M := fun _ ↦ ℂ_[p]) i 1 l := by
        simp [e]
      simpa only [semilinearEquivFun_apply, Pi.single_apply, eq_comm] using h1
    rw [hal, map_smulₛₗ, hcg, hval, neg_neg]
    split_ifs <;> simp
  simpa only [Multiset.map_const', Finset.card_val, Finset.card_univ] using
    hasHodgeTateJumps_of_basis hj e (k := fun _ ↦ -c) he_mem

end Cyclotomic

end PadicComplex
