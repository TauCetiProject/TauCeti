/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Semilinear conjugation of linear maps and normalizer stability

Let a group `G` act semilinearly on `R`-modules `M` and `N` (`SMulDistribClass G R M` and
`SMulDistribClass G R N`, i.e., `g • (r • x) = (g • r) • (g • x)`). Mathlib's
`LinearMap.conjugate` (in `Mathlib.RepresentationTheory.Maschke`) is defined for `k[G]`-modules,
where `G` acts `k`-linearly, and sends `v` to `g⁻¹ • π (g • v)`; here `G` twists scalars in `R`,
as for Galois actions on `A_inf`-modules and `B_dR`-valued functionals, and `semilinearConj g`
sends `x ↦ g • f (g⁻¹ • x)` (agreeing with `π.conjugate g⁻¹` in the `k`-linear setting).

For `f : M →ₗ[R] N` and `g : G`, `f.semilinearConj g` remains `R`-linear. When `g` normalizes a
subset `H ⊆ G` and preserves `S ⊆ M`, conjugation preserves `H`-equivariance on `S`, yielding
normalizer stability of equivariant-functional filtration conditions.

The same conjugation of linear equivalences, `LinearEquiv.semilinearConj`, gives an action of `G`
on `M ≃ₗ[R] M` by group automorphisms. It is a scoped instance in the namespace `LinearEquiv`:
Mathlib already lets the units of a ring of scalars act on linear equivalences by
`(a • e) x = a • e x`, so a global instance could give two different actions of one group.

## Main definitions

* `LinearMap.semilinearConj`: the `R`-linear conjugate `x ↦ g • f (g⁻¹ • x)` of `f : M →ₗ[R] N`.
* `LinearEquiv.semilinearConj`: the conjugate `x ↦ g • e (g⁻¹ • x)` of `e : M ≃ₗ[R] N`.
* `LinearEquiv.conjMulDistribMulAction`: the action of `G` on `M ≃ₗ[R] M` by conjugation.

## Main results

* `LinearMap.semilinearConj_zero`, `LinearMap.semilinearConj_add`: additivity in `f`.
* `LinearMap.semilinearConj_id`, `LinearMap.semilinearConj_comp`, `LinearMap.semilinearConj_smul`:
  conjugation preserves the identity and composition, and it is semilinear in `f`.
* `LinearMap.semilinearConj_one`, `LinearMap.semilinearConj_mul`,
  `LinearMap.semilinearConj_inv_semilinearConj`, `LinearMap.semilinearConj_semilinearConj_inv`,
  `LinearMap.semilinearConj_eq_self_iff`: group-action and equivariance properties.
* `LinearMap.semilinearConj_smul_eq_of_inv_conj_mem`,
  `LinearMap.semilinearConj_inv_smul_eq_of_conj_mem`,
  `LinearMap.semilinearConj_smul_eq_of_mem_normalizer`: normalizer preservation of
  `H`-equivariance on `S`.
* `LinearMap.apply_smul_mem_of_semilinearConj_inv_mem`,
  `LinearMap.apply_smul_mem_of_conj_mem`: normalizer stability of functional-cut filtration
  conditions under a commuting operator `T`.
* `LinearMap.exists_zpow_conj_of_comp_eq_id`: the conjugates of a linear retraction by the integer
  powers of semilinear automorphisms are linear retractions.
* `Module.Basis.exists_zpow_mapₛₗ`: the images of a basis under the integer powers of a semilinear
  automorphism are bases.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean` (`conjForm_mem_forms` and `smul_mem_kisinAinf`).
-/

public section

namespace LinearMap

section Basic

variable {G R M N : Type*} [Group G] [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [MulAction G R] [DistribMulAction G M] [DistribMulAction G N]
  [SMulDistribClass G R M] [SMulDistribClass G R N]

/-- The conjugate `x ↦ g • f (g⁻¹ • x)` of an `R`-linear map `f : M →ₗ[R] N` by an element `g : G`
acting semilinearly on `M` and `N`. -/
def semilinearConj (f : M →ₗ[R] N) (g : G) : M →ₗ[R] N where
  toFun x := g • f (g⁻¹ • x)
  map_add' x y := by rw [smul_add, map_add, smul_add]
  map_smul' r x := by
    rw [smul_distrib_smul, map_smul, smul_distrib_smul, smul_inv_smul, RingHom.id_apply]

@[simp]
theorem semilinearConj_apply (f : M →ₗ[R] N) (g : G) (x : M) :
    f.semilinearConj g x = g • f (g⁻¹ • x) := by rfl

@[simp]
theorem semilinearConj_zero (g : G) : (0 : M →ₗ[R] N).semilinearConj g = 0 := by ext x; simp

@[simp]
theorem semilinearConj_add (f₁ f₂ : M →ₗ[R] N) (g : G) :
    (f₁ + f₂).semilinearConj g = f₁.semilinearConj g + f₂.semilinearConj g := by ext x; simp

@[simp]
theorem semilinearConj_one (f : M →ₗ[R] N) : f.semilinearConj (1 : G) = f := by ext x; simp

theorem semilinearConj_mul (f : M →ₗ[R] N) (g₁ g₂ : G) :
    f.semilinearConj (g₁ * g₂) = (f.semilinearConj g₂).semilinearConj g₁ := by
  ext x; simp [mul_smul]

@[simp]
theorem semilinearConj_inv_semilinearConj (f : M →ₗ[R] N) (g : G) :
    (f.semilinearConj g).semilinearConj g⁻¹ = f := by
  rw [← semilinearConj_mul, inv_mul_cancel, semilinearConj_one]

@[simp]
theorem semilinearConj_semilinearConj_inv (f : M →ₗ[R] N) (g : G) :
    (f.semilinearConj g⁻¹).semilinearConj g = f := by
  rw [← semilinearConj_mul, mul_inv_cancel, semilinearConj_one]

/-- Semilinear conjugation fixes the identity map. -/
@[simp]
theorem semilinearConj_id (g : G) : (LinearMap.id : M →ₗ[R] M).semilinearConj g = LinearMap.id := by
  ext x; simp

/-- Semilinear conjugation respects the composition of linear maps. -/
@[simp]
theorem semilinearConj_comp {P : Type*} [AddCommMonoid P] [Module R P] [DistribMulAction G P]
    [SMulDistribClass G R P] (f : N →ₗ[R] P) (h : M →ₗ[R] N) (g : G) :
    (f ∘ₗ h).semilinearConj g = f.semilinearConj g ∘ₗ h.semilinearConj g := by
  ext x; simp

/-- A linear map `f` is fixed by semilinear conjugation by `g` if and only if `f` is
`g`-equivariant. -/
theorem semilinearConj_eq_self_iff (f : M →ₗ[R] N) (g : G) :
    f.semilinearConj g = f ↔ ∀ x : M, f (g • x) = g • f x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · simpa [semilinearConj_apply] using (LinearMap.congr_fun h (g • x)).symm
  · ext x; rw [semilinearConj_apply, ← h (g⁻¹ • x), smul_inv_smul]

/-- If `g⁻¹ H g ⊆ H` and `g⁻¹ • S ⊆ S`, then semilinear conjugation by `g` preserves
`H`-equivariance on `S`. -/
theorem semilinearConj_smul_eq_of_inv_conj_mem {H : Set G} {S : Set M} {g : G} {f : M →ₗ[R] N}
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (hS : ∀ x ∈ S, g⁻¹ • x ∈ S)
    (hf : ∀ x ∈ S, ∀ h ∈ H, f (h • x) = h • f x) {x : M} (hx : x ∈ S) {h : G} (hh : h ∈ H) :
    f.semilinearConj g (h • x) = h • f.semilinearConj g x := by
  have hconj := hf (g⁻¹ • x) (hS x hx) (g⁻¹ * h * g) (hg h hh)
  have hlhs : g⁻¹ • (h • x) = (g⁻¹ * h * g) • (g⁻¹ • x) := by simp [mul_smul]
  rw [semilinearConj_apply, semilinearConj_apply, hlhs, hconj, ← mul_smul, ← mul_assoc,
    mul_inv_cancel_left, mul_smul]

/-- If `g H g⁻¹ ⊆ H` and `g • S ⊆ S`, then semilinear conjugation by `g⁻¹` (`x ↦ g⁻¹ • f (g • x)`)
preserves `H`-equivariance on `S`. -/
theorem semilinearConj_inv_smul_eq_of_conj_mem {H : Set G} {S : Set M} {g : G} {f : M →ₗ[R] N}
    (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (hS : ∀ x ∈ S, g • x ∈ S)
    (hf : ∀ x ∈ S, ∀ h ∈ H, f (h • x) = h • f x) {x : M} (hx : x ∈ S) {h : G} (hh : h ∈ H) :
    f.semilinearConj g⁻¹ (h • x) = h • f.semilinearConj g⁻¹ x :=
  semilinearConj_smul_eq_of_inv_conj_mem (g := g⁻¹) (by simpa using hg) (by simpa using hS) hf hx hh

/-- Semilinear conjugation by an element of `Subgroup.normalizer H` preserving `S` under `g⁻¹`
preserves `H`-equivariance on `S`. -/
theorem semilinearConj_smul_eq_of_mem_normalizer {H : Set G} {S : Set M} {g : G}
    {f : M →ₗ[R] N} (hg : g ∈ Subgroup.normalizer H) (hS : ∀ x ∈ S, g⁻¹ • x ∈ S)
    (hf : ∀ x ∈ S, ∀ h ∈ H, f (h • x) = h • f x) {x : M} (hx : x ∈ S) {h : G} (hh : h ∈ H) :
    f.semilinearConj g (h • x) = h • f.semilinearConj g x :=
  semilinearConj_smul_eq_of_inv_conj_mem
    (fun k hk ↦ (Subgroup.mem_set_normalizer_iff''.mp hg k).mp hk) hS hf hx hh

/-- If a family `ℱ` of `R`-linear maps is closed under `semilinearConj g⁻¹`, `W ⊆ N` is
`g`-stable, and `g • T x = T (g • x)`, then `∀ f ∈ ℱ, f (T x) ∈ W` implies
`∀ f ∈ ℱ, f (T (g • x)) ∈ W`. -/
theorem apply_smul_mem_of_semilinearConj_inv_mem {ℱ : Set (M →ₗ[R] N)} {W : Set N} {T : M → M}
    {g : G} {x : M} (hℱ : ∀ f ∈ ℱ, f.semilinearConj g⁻¹ ∈ ℱ) (hW : ∀ y ∈ W, g • y ∈ W)
    (hT : g • T x = T (g • x)) (hx : ∀ f ∈ ℱ, f (T x) ∈ W) {f : M →ₗ[R] N} (hf : f ∈ ℱ) :
    f (T (g • x)) ∈ W := by
  simpa [semilinearConj_apply, hT] using hW _ (hx (f.semilinearConj g⁻¹) (hℱ f hf))

/-- If `g H g⁻¹ ⊆ H`, `g` preserves `S ⊆ M` and `W ⊆ N`, and `g • T x = T (g • x)`, then
membership of `f (T x)` in `W` for all `H`-equivariant `R`-linear maps `f` on `S` is preserved
when replacing `x` by `g • x`. -/
theorem apply_smul_mem_of_conj_mem {H : Set G} {S : Set M} {W : Set N} {T : M → M}
    {g : G} {x : M} (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (hS : ∀ y ∈ S, g • y ∈ S)
    (hW : ∀ y ∈ W, g • y ∈ W) (hT : g • T x = T (g • x))
    (hx : ∀ f : M →ₗ[R] N, (∀ y ∈ S, ∀ h ∈ H, f (h • y) = h • f y) → f (T x) ∈ W)
    {f : M →ₗ[R] N} (hf : ∀ y ∈ S, ∀ h ∈ H, f (h • y) = h • f y) :
    f (T (g • x)) ∈ W :=
  apply_smul_mem_of_semilinearConj_inv_mem
    (ℱ := {f : M →ₗ[R] N | ∀ y ∈ S, ∀ h ∈ H, f (h • y) = h • f y})
    (fun _ hf' _ hy _ hh ↦ semilinearConj_inv_smul_eq_of_conj_mem hg hS hf' hy hh)
    hW hT hx hf

end Basic

section CommSemiring

variable {G R M N : Type*} [Group G] [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [MulAction G R] [DistribMulAction G M] [DistribMulAction G N]
  [SMulDistribClass G R M] [SMulDistribClass G R N]

/-- Semilinear conjugation by `g` is semilinear along the action of `g` on the scalars. -/
@[simp]
theorem semilinearConj_smul (r : R) (f : M →ₗ[R] N) (g : G) :
    (r • f).semilinearConj g = (g • r) • f.semilinearConj g := by
  ext x; simp [smul_distrib_smul]

end CommSemiring

end LinearMap

namespace LinearEquiv

variable {G R M N : Type*} [Group G] [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [MulAction G R] [DistribMulAction G M] [DistribMulAction G N]
  [SMulDistribClass G R M] [SMulDistribClass G R N]

/-- The conjugate `x ↦ g • e (g⁻¹ • x)` of an `R`-linear equivalence `e : M ≃ₗ[R] N` by an
element `g : G` acting semilinearly on `M` and `N`. Its inverse is the conjugate of `e.symm`. -/
def semilinearConj (e : M ≃ₗ[R] N) (g : G) : M ≃ₗ[R] N where
  __ := (e : M →ₗ[R] N).semilinearConj g
  invFun := (e.symm : N →ₗ[R] M).semilinearConj g
  left_inv x := by simp
  right_inv x := by simp

/-- The conjugate `e.semilinearConj g` sends `x` to `g • e (g⁻¹ • x)`. -/
@[simp]
theorem semilinearConj_apply (e : M ≃ₗ[R] N) (g : G) (x : M) :
    e.semilinearConj g x = g • e (g⁻¹ • x) :=
  (e : M →ₗ[R] N).semilinearConj_apply g x

/-- The conjugate of `e` as a linear map is the conjugate of the linear map of `e`. -/
@[simp]
theorem toLinearMap_semilinearConj (e : M ≃ₗ[R] N) (g : G) :
    (e.semilinearConj g : M →ₗ[R] N) = (e : M →ₗ[R] N).semilinearConj g := by
  ext x; simp

/-- The inverse of the conjugate of `e` is the conjugate of the inverse of `e`. -/
@[simp]
theorem symm_semilinearConj (e : M ≃ₗ[R] N) (g : G) :
    (e.semilinearConj g).symm = e.symm.semilinearConj g := by
  ext x; rw [symm_apply_eq]; simp

/-- A group that acts semilinearly on `M` acts on the `R`-linear automorphisms of `M` by
conjugation, `g • e = e.semilinearConj g`. -/
scoped instance conjSMul : SMul G (M ≃ₗ[R] M) where
  smul g e := e.semilinearConj g

/-- The conjugation action of `g` on `e` is the conjugate `e.semilinearConj g`. -/
theorem conj_smul_def (g : G) (e : M ≃ₗ[R] M) : g • e = e.semilinearConj g := (rfl)

/-- The conjugation action: `g • e` sends `x` to `g • e (g⁻¹ • x)`. -/
@[simp]
theorem conj_smul_apply (g : G) (e : M ≃ₗ[R] M) (x : M) : (g • e) x = g • e (g⁻¹ • x) :=
  e.semilinearConj_apply g x

/-- The action of `G` on `M ≃ₗ[R] M` by conjugation is an action by group automorphisms. -/
scoped instance conjMulDistribMulAction : MulDistribMulAction G (M ≃ₗ[R] M) where
  one_smul e := ext fun x ↦ by simp
  mul_smul g h e := ext fun x ↦ by simp [mul_smul]
  smul_mul g e e' := ext fun x ↦ by simp
  smul_one g := ext fun x ↦ by simp

end LinearEquiv

/-! ### The powers of a semilinear automorphism -/

/-- Let `F` and `F'` be bijective endomorphisms of `M` and `M'`, semilinear for the same
automorphism of `R`, and let `f : M' → M` be a linear map that intertwines them. If `r` is a linear
retraction of `f`, then so are its conjugates `ρ k = F'ᵏ ∘ r ∘ F⁻ᵏ` for all integers `k`. They
satisfy `ρ (k + 1) ∘ F = F' ∘ ρ k`. -/
theorem LinearMap.exists_zpow_conj_of_comp_eq_id {R M M' : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid M'] [Module R M'] {σ σ' : R →+* R} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] {F : M →ₛₗ[σ] M} {F' : M' →ₛₗ[σ] M'} (hF : Function.Bijective F)
    (hF' : Function.Bijective F') {f : M' →ₗ[R] M} (hf : ∀ m, f (F' m) = F (f m)) {r : M →ₗ[R] M'}
    (hr : r.comp f = .id) :
    ∃ ρ : ℤ → M →ₗ[R] M', ρ 0 = r ∧ (∀ k m, ρ (k + 1) (F m) = F' (ρ k m)) ∧
      ∀ k, (ρ k).comp f = .id := by
  let T : Equiv.Perm (M →ₗ[R] M') :=
    ((LinearEquiv.ofBijective F hF).arrowCongrAddEquiv (LinearEquiv.ofBijective F' hF')).toEquiv
  have hT (g : M →ₗ[R] M') (m : M) : T g (F m) = F' (g m) := by
    have h : (LinearEquiv.ofBijective F hF).symm (F m) = m :=
      (LinearEquiv.ofBijective F hF).symm_apply_apply m
    simp [T, h]
  have hTf (g : M →ₗ[R] M') : (T g).comp f = .id ↔ g.comp f = .id := by
    simp only [LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.id_apply]
    rw [hF'.surjective.forall]
    simp only [hf, hT, hF'.injective.eq_iff]
  have hstep (k : ℤ) : (T ^ (k + 1)) r = T ((T ^ k) r) := by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  refine ⟨fun k ↦ (T ^ k) r, by simp, fun k m ↦ by simp only [hstep, hT], fun k ↦ ?_⟩
  beta_reduce
  induction k using Int.induction_on with
  | zero => simpa using hr
  | succ k ih => rwa [hstep, hTf]
  | pred k ih => rwa [← hTf, ← hstep, sub_add_cancel]

/-- The images `Fᵏ ∘ b` of a basis `b` of `M` under the integer powers of a semilinear automorphism
`F` of `M`, as bases. -/
theorem Module.Basis.exists_zpow_mapₛₗ {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {τ τ' : R →+* R} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    (b : Basis ι R M) (F : M ≃ₛₗ[τ] M) :
    ∃ B : ℤ → Basis ι R M, B 0 = b ∧ ∀ k, B (k + 1) = (B k).mapₛₗ F := by
  let T : Equiv.Perm (Basis ι R M) :=
    ⟨fun b ↦ b.mapₛₗ F, fun b ↦ b.mapₛₗ F.symm, fun b ↦ by ext; simp, fun b ↦ by ext; simp⟩
  have hT (k : ℤ) : (T ^ (k + 1)) b = T ((T ^ k) b) := by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  exact ⟨fun k ↦ (T ^ k) b, by simp, hT⟩
