/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Hilbert90.TameLevel

/-!
# Twisted roots for the entrywise action on `GL_n` of a finite field

Let a group `G` act faithfully on a finite field `L` by ring automorphisms, and let `G` act on
`GL n L` entrywise (`Matrix.GeneralLinearGroup.mapMulAut`). For every `σ : G` there is a twisted
root function for `σ` (`SemidirectProduct.IsTwistedRoot`): a map `ρ : GL n L → GL n L` commuting
with conjugation such that `ρ γ * σ (ρ γ) * ⋯ * σ^(d - 1) (ρ γ) = γ` for every `γ` with entries
fixed by `σ`, where `d = orderOf σ`. In `GL n L ⋊ G` the elements `inl (ρ γ) * inr σ` are then the
roots of Shintani descent: by `SemidirectProduct.IsTwistedRoot`, they are `d`-th roots of the
`inl γ`, compatible with conjugation by matrices with entries in the fixed field of `σ`, and every
element over `σ` is conjugate by a matrix to one of them.

For `L = k'` and `G = Gal(k'/k)`, the matrices fixed by `σ` form `GL_n(k₀)`, `k₀` the fixed field
of `σ`, and `GL n L ⋊ G` is the group `GL_n(k') ⋊ Gal(k'/k)` of Shintani descent.

## Implementation notes

All the roots come from one unit. Let `N` be the order of `GL n L` and `R = L[X]/(X ^ N - 1)`,
with `σ` acting on coefficients. The class `c` of `X` is a unit of `R` fixed by `σ`, so by Hilbert's
Theorem 90 for the finite ring `R`
(`TauCeti.TameHilbert90.IsTameAtLevel.exists_prod_range_pow_eq_of_finite`) it is the twisted norm
`z * σ z * ⋯ * σ^(d - 1) z` of a unit `z`. The root function sends `g` to the image of `z` under
evaluation at `g`, which is defined since `g ^ N = 1`.

## Main results

* `Matrix.GeneralLinearGroup.exists_isTwistedRoot_mapMulAut`: a twisted root function exists for
  every `σ : G`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* The construction follows `New.exists_isRootChoice` and `New.exists_isRootChoice_GL` in
  `src/Lib/LocalGL/Shintani/CosetRootChoice.lean` and `src/Lib/LocalGL/Shintani/CosetDescent.lean`
  of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Polynomial TauCeti.TameHilbert90

namespace Matrix.GeneralLinearGroup

variable {n L G : Type*} [Fintype n] [DecidableEq n] [Field L] [Group G] [MulSemiringAction G L]

variable (n L) in
/-- The polynomial `X ^ N - 1`, `N` the order of `GL n L`, which kills every invertible matrix. -/
private noncomputable def cyclePoly : L[X] := X ^ Nat.card (GL n L) - 1

private theorem aeval_cyclePoly (g : GL n L) :
    aeval (g : Matrix n n L) (cyclePoly n L) = 0 := by
  simp [cyclePoly, ← Units.val_pow_eq_pow_val, pow_card_eq_one']

private theorem map_cyclePoly (f : L →+* L) : (cyclePoly n L).map f = cyclePoly n L := by
  simp [cyclePoly]

private theorem root_cyclePoly_pow :
    AdjoinRoot.root (cyclePoly n L) ^ Nat.card (GL n L) = 1 :=
  AdjoinRoot.root_X_pow_sub_one_pow _

/-- Evaluation at an invertible matrix `g`, from `L[X]/(X ^ N - 1)` to `Matrix n n L`. -/
private noncomputable def evalAt (g : GL n L) :
    AdjoinRoot (cyclePoly n L) →ₐ[L] Matrix n n L :=
  (AdjoinRoot.algHomEquiv _ _).symm ⟨g, aeval_cyclePoly g⟩

private theorem evalAt_root (g : GL n L) :
    evalAt g (AdjoinRoot.root (cyclePoly n L)) = g :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

variable (n) in
/-- The action of `σ` on the coefficients of `L[X]/(X ^ N - 1)`. -/
private noncomputable def coeffMap (σ : G) :
    AdjoinRoot (cyclePoly n L) →+* AdjoinRoot (cyclePoly n L) :=
  AdjoinRoot.map (MulSemiringAction.toRingHom G L σ) _ _ (dvd_of_eq (map_cyclePoly _).symm)

private theorem coeffMap_pow_of (σ : G) (k : ℕ) (a : L) :
    (coeffMap n σ ^ k) (AdjoinRoot.of _ a) = AdjoinRoot.of (cyclePoly n L) ((σ ^ k) • a) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    calc (coeffMap n σ ^ (k + 1)) (AdjoinRoot.of _ a)
        = (coeffMap n σ ^ k) (AdjoinRoot.of _ (σ • a)) := by
          rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, coeffMap, AdjoinRoot.map_of,
            MulSemiringAction.toRingHom_apply]
      _ = AdjoinRoot.of _ ((σ ^ (k + 1)) • a) := by rw [ih, pow_succ, mul_smul]

private theorem coeffMap_pow_root (σ : G) (k : ℕ) :
    (coeffMap n σ ^ k) (AdjoinRoot.root (cyclePoly n L)) = AdjoinRoot.root (cyclePoly n L) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, coeffMap, AdjoinRoot.map_root,
      ← coeffMap, ih]

/-- The action of `σ` on `L[X]/(X ^ N - 1)` is tame with exponent `orderOf σ` at level `1`. -/
private theorem isTameAtLevel_coeffMap [Finite L] [FaithfulSMul G L] (σ : G) :
    IsTameAtLevel (coeffMap n σ (L := L)) (orderOf σ) 1 where
  map_level := map_one _
  exists_dvd_sum_range_pow_sub_one := ⟨0, one_dvd _⟩
  pow_eq_one := AdjoinRoot.ringHom_ext
    (RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, coeffMap_pow_of, pow_orderOf_eq_one, one_smul,
        RingHom.one_def, RingHom.id_apply])
    (by rw [coeffMap_pow_root, RingHom.one_def, RingHom.id_apply])
  pos := by
    rw [← orderOf_injective (MulAction.toPermHom G L) (MulAction.toPerm_injective) σ]
    exact orderOf_pos _
  mem_of_forall_sub_mem i hi P _ hP := by
    have hne : σ ^ i ≠ 1 := pow_ne_one_of_lt_orderOf hi.1.ne' hi.2
    obtain ⟨a, ha⟩ : ∃ a : L, (σ ^ i) • a ≠ a := by
      by_contra! h
      exact hne (FaithfulSMul.eq_of_smul_eq_smul fun a ↦ by rw [h, one_smul])
    have hmem := hP (AdjoinRoot.of _ a)
    rw [coeffMap_pow_of, ← map_sub] at hmem
    have hunit : IsUnit (AdjoinRoot.of (cyclePoly n L) ((σ ^ i) • a - a)) :=
      (sub_ne_zero.mpr ha).isUnit.map _
    exact P.eq_top_of_isUnit_mem hmem hunit ▸ Submodule.mem_top

/-- Evaluation commutes with conjugation: `evalAt (x * g * x⁻¹) w = x * evalAt g w * x⁻¹`. -/
private theorem evalAt_mul_mul_inv (x g : GL n L) (w : AdjoinRoot (cyclePoly n L)) :
    evalAt (x * g * x⁻¹) w = (x : Matrix n n L) * evalAt g w * (x⁻¹ : GL n L) := by
  have h : evalAt (x * g * x⁻¹) = (innerAut x).toAlgHom.comp (evalAt g) :=
    AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, evalAt_root, AlgEquiv.coe_toAlgHom, innerAut_apply,
        Units.val_mul])
  simp only [h, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, innerAut_apply]

/-- For `γ` with entries fixed by `σ`, evaluation at `γ` intertwines the actions of `σ`. -/
private theorem evalAt_coeffMap {σ : G} {γ : GL n L} (hγ : mapMulAut n L G σ γ = γ)
    (w : AdjoinRoot (cyclePoly n L)) :
    evalAt γ (coeffMap n σ w) = (evalAt γ w).map (σ • ·) := by
  have h : (evalAt γ : AdjoinRoot (cyclePoly n L) →+* Matrix n n L).comp (coeffMap n σ) =
      (MulSemiringAction.toRingHom G L σ).mapMatrix.comp (evalAt γ) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun a ↦ ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.coe_coe, coeffMap, AdjoinRoot.map_of,
        MulSemiringAction.toRingHom_apply]
      simp only [← AdjoinRoot.algebraMap_eq, AlgHom.commutes]
      ext i j
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, apply_ite (σ • ·)]
    · ext i j
      simp only [RingHom.comp_apply, RingHom.coe_coe, coeffMap, AdjoinRoot.map_root, evalAt_root,
        RingHom.mapMatrix_apply, Matrix.map_apply, MulSemiringAction.toRingHom_apply]
      rw [← coe_mapMulAut_apply, hγ]
  exact congr($h w)

/-- **Existence of twisted roots.** If a group `G` acts faithfully on a finite field `L` by ring
automorphisms, then for every `σ : G` there is a twisted root function for `σ` acting entrywise on
`GL n L`: a map `ρ` commuting with conjugation whose twisted norm over the order of `σ` is the
identity on the matrices fixed by `σ`. -/
theorem exists_isTwistedRoot_mapMulAut [Finite L] [FaithfulSMul G L] (σ : G) :
    ∃ ρ : GL n L → GL n L, SemidirectProduct.IsTwistedRoot (mapMulAut n L G) σ ρ := by
  set R := AdjoinRoot (cyclePoly n L)
  have hN : Nat.card (GL n L) ≠ 0 := Nat.card_pos.ne'
  have hmonic : (cyclePoly n L).Monic := by
    rw [cyclePoly, ← C_1]
    exact monic_X_pow_sub_C 1 hN
  have : Module.Finite L R := hmonic.finite_adjoinRoot
  have : Finite R := Module.finite_of_finite L
  -- The class `c` of `X`, a unit of `R` fixed by `σ`, is a twisted norm `z * σ z * ⋯`.
  let c : Rˣ := Units.ofPowEqOne _ _ (root_cyclePoly_pow (n := n) (L := L)) hN
  obtain ⟨z, -, -, hz⟩ := (isTameAtLevel_coeffMap σ).exists_prod_range_pow_eq_of_finite (x := c)
    (AdjoinRoot.map_root _ _ _ _) (one_dvd _)
  refine ⟨fun g ↦ Units.map (evalAt g : R →* Matrix n n L) z, fun x g ↦ ?_, fun {γ} hγ ↦ ?_⟩
  · ext : 1
    simpa using evalAt_mul_mul_inv x g z
  -- Evaluation at `γ` carries the action of `σ` on `Rˣ` to its action on `GL n L`, so it carries
  -- the twisted norm of `z`, which is `c`, to the twisted norm of `ρ γ`.
  let ψ : Rˣ →* GL n L := Units.map (evalAt γ : R →* Matrix n n L)
  let τ : Rˣ →* Rˣ := Units.map (coeffMap n σ (L := L) : R →* R)
  have hψ (u : Rˣ) : ψ (τ u) = (mapMulAut n L G σ).toMonoidHom (ψ u) := by
    ext i j
    simp [ψ, τ, evalAt_coeffMap hγ]
  have hτ : τ.twistedNorm (orderOf σ) z = c := by
    ext
    rw [← Units.coeHom_apply, MonoidHom.map_twistedNorm _ (τ' := (coeffMap n σ (L := L) : R →* R))
      (fun u ↦ by rw [Units.coeHom_apply, Units.coeHom_apply, Units.coe_map]),
      MonoidHom.twistedNorm_ringHom_eq_prod_pow, Units.coeHom_apply, hz]
  rw [← MonoidHom.map_twistedNorm ψ hψ, hτ]
  ext : 1
  exact evalAt_root γ

end Matrix.GeneralLinearGroup
