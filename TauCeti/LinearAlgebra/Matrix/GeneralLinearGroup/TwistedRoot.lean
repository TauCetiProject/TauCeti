/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Shintani.Norm
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Hilbert90.AdjoinRoot

/-!
# Twisted roots for the entrywise action on `GL_n` of a finite field

Let a group `G` act on a finite field `L` by ring automorphisms, and let `G` act on `GL n L`
entrywise (`TauCeti.glMapMulAut`). Let `σ : G` act on `L` by a permutation of order `orderOf σ`
(for instance, `G` acts faithfully). Then there is a twisted root function for `σ`
(`MonoidHom.IsTwistedRoot`): a map `ρ` from the matrices with entries fixed by `σ` to `GL n L`,
compatible with conjugation, such that `ρ γ * σ (ρ γ) * ⋯ * σ^(d - 1) (ρ γ) = γ`, where
`d = orderOf σ`. Moreover `ρ γ` is a polynomial in `γ`. In `GL n L ⋊ G` the elements
`inl (ρ γ) * inr σ` are then the roots of Shintani descent: by `MonoidHom.IsTwistedRoot`, they are
`d`-th roots of the `inl γ`, compatible with conjugation by matrices with entries in the fixed field
of `σ`, and every element over `σ` is conjugate by a matrix to one of them.

For `L = k'` and `G = Gal(k'/k)`, the matrices fixed by `σ` form `GL_n(k₀)`, `k₀` the fixed field
of `σ`, and `GL n L ⋊ G` is the group `GL_n(k') ⋊ Gal(k'/k)` of Shintani descent.

## Implementation notes

All the roots come from one unit. Let `N` be the order of `GL n L` and `R = L[X]/(X ^ N - 1)`,
with `σ` acting on coefficients. The class `c` of `X` is a unit of `R` fixed by `σ`, and the action
of `σ` on `R` is tame (`TauCeti.TameHilbert90.isTameAtLevel_adjoinRootMap`), so by Hilbert's
Theorem 90 for the finite ring `R`
(`TauCeti.TameHilbert90.IsTameAtLevel.exists_prod_range_pow_eq_of_finite`) `c` is the twisted norm
`z * σ z * ⋯ * σ^(d - 1) z` of a unit `z`. The root function sends `γ` to the image of `z` under
evaluation at `γ`, which is defined since `γ ^ N = 1`.

## Main results

* `TauCeti.exists_isTwistedRoot_glMapMulAut`: a twisted root function exists for `σ`, and it can
  be chosen with `ρ γ ∈ Algebra.adjoin L {γ}` for every `γ`.
* `TauCeti.fixedSubgroup_glMapMulAut_eq_range_map`: when the elements of `S` fixed by `σ : G` are
  exactly those of a subring `R`, the fixed subgroup of `glMapMulAut n S G σ` is the image of
  `GL n R`; `TauCeti.fixedSubgroupGlMapMulAutEquiv` is the resulting identification of `GL n R`
  with that fixed subgroup.
* `TauCeti.fixedSubgroup_glMapMulAut_eq_range_map_of_prime_finrank`: for a field extension `k'/k`
  of prime degree, every non-identity `k`-automorphism of `k'` fixes precisely the image of
  `GL_n(k)`.
* `AlgEquiv.exists_conj_pow_orderOf_eq_map`, `AlgEquiv.exists_isConj_map_shintaniNorm`: every
  element over `σ ∈ Gal(k'/k)` in `GL_n(k') ⋊ Gal(k'/k)` is `GL_n(k')`-conjugate to one whose
  `orderOf σ`-th power lies in `GL_n(k₀)`; in particular `σ.shintaniNorm δ` is conjugate in
  `GL_n(k')` to an element of `GL_n(k₀)`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* The construction follows `New.exists_isRootChoice` and `New.exists_isRootChoice_GL` in
  `src/Lib/LocalGL/Shintani/CosetRootChoice.lean` and `src/Lib/LocalGL/Shintani/CosetDescent.lean`
  of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Matrix Polynomial TauCeti.TameHilbert90

namespace TauCeti

variable {n L G : Type*} [Fintype n] [DecidableEq n] [Field L] [Group G] [MulSemiringAction G L]

variable (n L) in
/-- The polynomial `X ^ N - 1`, `N` the order of `GL n L`, which kills every invertible matrix. -/
private noncomputable def cyclePoly : L[X] := X ^ Nat.card (GL n L) - 1

private theorem aeval_cyclePoly (g : GL n L) :
    aeval (g : Matrix n n L) (cyclePoly n L) = 0 := by
  simp [cyclePoly, ← Units.val_pow_eq_pow_val, pow_card_eq_one']

private theorem map_cyclePoly (f : L →+* L) : (cyclePoly n L).map f = cyclePoly n L := by
  simp [cyclePoly]

/-- Evaluation at an invertible matrix `g`, from `L[X]/(X ^ N - 1)` to `Matrix n n L`. -/
private noncomputable def evalAt (g : GL n L) :
    AdjoinRoot (cyclePoly n L) →ₐ[L] Matrix n n L :=
  (AdjoinRoot.algHomEquiv _ _).symm ⟨g, aeval_cyclePoly g⟩

private theorem evalAt_root (g : GL n L) :
    evalAt g (AdjoinRoot.root (cyclePoly n L)) = g :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

/-- Evaluation at `g` takes values in the polynomials in `g`. -/
private theorem evalAt_mem_adjoin (g : GL n L) (w : AdjoinRoot (cyclePoly n L)) :
    evalAt g w ∈ Algebra.adjoin L {(g : Matrix n n L)} := by
  induction w using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, evalAt_root]
    exact aeval_mem_adjoin_singleton L _

variable (n) in
/-- The action of `σ` on the coefficients of `L[X]/(X ^ N - 1)`. -/
private noncomputable def coeffMap (σ : G) :
    AdjoinRoot (cyclePoly n L) →+* AdjoinRoot (cyclePoly n L) :=
  AdjoinRoot.map (MulSemiringAction.toRingHom G L σ) _ _ (dvd_of_eq (map_cyclePoly _).symm)

/-- Evaluation commutes with conjugation: `evalAt (x * g * x⁻¹) w = x * evalAt g w * x⁻¹`. -/
private theorem evalAt_mul_mul_inv (x g : GL n L) (w : AdjoinRoot (cyclePoly n L)) :
    evalAt (x * g * x⁻¹) w = (x : Matrix n n L) * evalAt g w * (x⁻¹ : GL n L) := by
  have h : evalAt (x * g * x⁻¹) = (GeneralLinearGroup.innerAut x).toAlgHom.comp (evalAt g) :=
    AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, evalAt_root, AlgEquiv.coe_toAlgHom,
        GeneralLinearGroup.innerAut_apply, Units.val_mul])
  simp only [h, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, GeneralLinearGroup.innerAut_apply]

/-- For `γ` with entries fixed by `σ`, evaluation at `γ` intertwines the actions of `σ`. -/
private theorem evalAt_coeffMap {σ : G} {γ : GL n L} (hγ : glMapMulAut n L G σ γ = γ)
    (w : AdjoinRoot (cyclePoly n L)) :
    evalAt γ (coeffMap n σ w) = (evalAt γ w).map (MulSemiringAction.toRingHom G L σ) := by
  have h : (evalAt γ : AdjoinRoot (cyclePoly n L) →+* Matrix n n L).comp (coeffMap n σ) =
      (MulSemiringAction.toRingHom G L σ).mapMatrix.comp (evalAt γ) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun a ↦ ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.coe_coe, coeffMap, AdjoinRoot.map_of]
      simp only [← AdjoinRoot.algebraMap_eq, AlgHom.commutes, RingHom.mapMatrix_apply,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map (map_zero _),
        MulSemiringAction.toRingHom_apply, Pi.algebraMap_def, Algebra.algebraMap_self,
        RingHom.id_apply]
    · ext i j
      simp only [RingHom.comp_apply, RingHom.coe_coe, coeffMap, AdjoinRoot.map_root, evalAt_root,
        RingHom.mapMatrix_apply, Matrix.map_apply, MulSemiringAction.toRingHom_apply]
      rw [← coe_glMapMulAut_apply, hγ]
  simpa using RingHom.congr_fun h w

/-- **Existence of twisted roots.** Let a group `G` act on a finite field `L` by ring
automorphisms, and let `σ : G` act on `L` by a permutation of order `orderOf σ`. Then there is a
twisted root function `ρ` for `σ` acting entrywise on `GL n L`: a map from the matrices fixed by
`σ` to `GL n L`, compatible with conjugation, whose twisted norm over the order of `σ` is the
identity. Moreover `ρ γ` can be chosen in the subalgebra generated by `γ`. -/
theorem exists_isTwistedRoot_glMapMulAut [Finite L] (σ : G)
    (hσ : orderOf (MulAction.toPermHom G L σ) = orderOf σ) :
    ∃ ρ : fixedSubgroup (glMapMulAut n L G σ).toMonoidHom → GL n L,
      (glMapMulAut n L G).IsTwistedRoot σ ρ ∧
        ∀ γ : fixedSubgroup (glMapMulAut n L G σ).toMonoidHom,
          (ρ γ : Matrix n n L) ∈ Algebra.adjoin L {((γ : GL n L) : Matrix n n L)} := by
  have hN : Nat.card (GL n L) ≠ 0 := Nat.card_pos.ne'
  have hmonic : (cyclePoly n L).Monic := by
    rw [cyclePoly, ← C_1]
    exact monic_X_pow_sub_C 1 hN
  have : Module.Finite L (AdjoinRoot (cyclePoly n L)) := hmonic.finite_adjoinRoot
  have : Finite (AdjoinRoot (cyclePoly n L)) := Module.finite_of_finite L
  -- The class `c` of `X`, a unit of `R` fixed by `σ`, is a twisted norm `z * σ z * ⋯`.
  let c : (AdjoinRoot (cyclePoly n L))ˣ :=
    Units.ofPowEqOne (AdjoinRoot.root (cyclePoly n L)) _ (AdjoinRoot.root_X_pow_sub_one_pow _) hN
  have hc : (c : AdjoinRoot (cyclePoly n L)) = AdjoinRoot.root (cyclePoly n L) :=
    Units.val_ofPowEqOne _ _ _ _
  obtain ⟨z, -, -, hz⟩ :=
    (isTameAtLevel_adjoinRootMap (orderOf_pos_iff.mp (hσ ▸ orderOf_pos _)) hσ
      (map_cyclePoly _)).exists_prod_range_pow_eq_of_finite
      (x := c) (AdjoinRoot.map_root _ _ _ _) (one_dvd _)
  refine ⟨fun γ ↦ Units.map (evalAt (γ : GL n L)).toMonoidHom z,
    ⟨fun {x γ δ} hxγ ↦ ?_, fun γ ↦ ?_⟩, fun γ ↦ ?_⟩
  · ext : 1
    simp [← hxγ, evalAt_mul_mul_inv]
  -- Evaluation at `γ` carries the action of `σ` on `Rˣ` to its action on `GL n L`, so it carries
  -- the twisted norm of `z`, which is `c`, to the twisted norm of `ρ γ`.
  · have hγ : glMapMulAut n L G σ γ = γ := mem_fixedSubgroup.mp γ.property
    let ψ := Units.map (evalAt (γ : GL n L)).toMonoidHom
    let τ := Units.map (coeffMap n σ (L := L)).toMonoidHom
    have hψ (u : (AdjoinRoot (cyclePoly n L))ˣ) :
        ψ (τ u) = (glMapMulAut n L G σ).toMonoidHom (ψ u) := by
      ext i j
      simp [ψ, τ, evalAt_coeffMap hγ]
    have hτ : τ.twistedNorm (orderOf σ) z = c := by
      have h := (Units.coeHom _).map_twistedNorm (τ := τ) (τ' := (coeffMap n σ (L := L) : _ →* _))
        (fun u ↦ by simp [τ]) (orderOf σ) z
      rw [Units.coeHom_apply, Units.coeHom_apply, MonoidHom.twistedNorm_ringHom_eq_prod_pow] at h
      exact Units.ext (h.trans hz)
    rw [← MonoidHom.map_twistedNorm ψ hψ, hτ]
    ext : 1
    simp [ψ, hc, evalAt_root]
  · simpa using evalAt_mem_adjoin _ _

/-- When the elements of `S` fixed by `σ : G` are exactly those coming from a subring `R`, the fixed
subgroup of `glMapMulAut n S G σ` is the range of scalar extension `GL n R → GL n S`. -/
theorem fixedSubgroup_glMapMulAut_eq_range_map {R S : Type*} [CommRing R] [CommRing S]
    [MulSemiringAction G S] [Algebra R S] [FaithfulSMul R S] {σ : G}
    (hσ : Set.range (algebraMap R S) = Function.fixedPoints (σ • ·)) :
    fixedSubgroup (glMapMulAut n S G σ).toMonoidHom =
      (GeneralLinearGroup.map (n := n) (algebraMap R S)).range := by
  have hentry (g : GL n S) (hg : glMapMulAut n S G σ g = g) (i j : n) :
      (g : Matrix n n S) i j ∈ (algebraMap R S).range :=
    hσ.ge (by simpa [Function.IsFixedPt] using congr($hg i j))
  ext g
  rw [mem_fixedSubgroup]
  refine ⟨fun h ↦ (GeneralLinearGroup.mem_range_map_iff_of_injective
    (FaithfulSMul.algebraMap_injective R S)).2 ⟨hentry g h, hentry g⁻¹ ?_⟩, ?_⟩
  · rw [map_inv]
    exact congrArg _ h
  · rintro ⟨g, rfl⟩
    ext i j
    simpa [Function.IsFixedPt] using hσ.le ⟨g.val i j, rfl⟩

/-- In a field extension `k'/k` of prime degree, the fixed subgroup of the entrywise action of any
non-identity `k`-automorphism `σ` of `k'` is the range of scalar extension `GL_n(k) → GL_n(k')`. -/
theorem fixedSubgroup_glMapMulAut_eq_range_map_of_prime_finrank {k k' n : Type*} [Field k]
    [Field k'] [Algebra k k'] [Fintype n] [DecidableEq n]
    (hp : Nat.Prime (Module.finrank k k')) {σ : k' ≃ₐ[k] k'} (hσ : σ ≠ 1) :
    fixedSubgroup (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom =
      (GeneralLinearGroup.map (n := n) (algebraMap k k')).range := by
  -- There is no field strictly between `k` and `k'`, and the fixed field of `σ` is not `k'`.
  have := IntermediateField.isSimpleOrder_of_finrank_prime k k' hp
  have hfix : IntermediateField.fixedField (Subgroup.zpowers σ) = ⊥ :=
    (eq_bot_or_eq_top _).resolve_right fun htop ↦ hσ <| AlgEquiv.ext fun x ↦
      (IntermediateField.mem_fixedField_zpowers_iff σ x).1 (htop.ge IntermediateField.mem_top)
  refine fixedSubgroup_glMapMulAut_eq_range_map (Set.ext fun x ↦ ?_)
  rw [← IntermediateField.mem_bot, ← hfix]
  exact IntermediateField.mem_fixedField_zpowers_iff σ x

/-- When the elements of `S` fixed by `σ : G` are exactly those coming from a subring `R`, the map
`GL n R → GL n S` identifies `GL n R` with the fixed subgroup of `glMapMulAut n S G σ`. -/
noncomputable def fixedSubgroupGlMapMulAutEquiv {R S : Type*} [CommRing R] [CommRing S]
    [MulSemiringAction G S] [Algebra R S] [FaithfulSMul R S] {σ : G}
    (hσ : Set.range (algebraMap R S) = Function.fixedPoints (σ • ·)) :
    GL n R ≃* fixedSubgroup (glMapMulAut n S G σ : GL n S →* GL n S) :=
  (MonoidHom.ofInjective
      (GeneralLinearGroup.map_injective (FaithfulSMul.algebraMap_injective R S))).trans
    (MulEquiv.subgroupCongr (fixedSubgroup_glMapMulAut_eq_range_map hσ).symm)

/-- Evaluation of `fixedSubgroupGlMapMulAutEquiv` on `g : GL n R`. -/
@[simp]
theorem coe_fixedSubgroupGlMapMulAutEquiv_apply {R S : Type*} [CommRing R] [CommRing S]
    [MulSemiringAction G S] [Algebra R S] [FaithfulSMul R S] {σ : G}
    (hσ : Set.range (algebraMap R S) = Function.fixedPoints (σ • ·)) (g : GL n R) :
    ((fixedSubgroupGlMapMulAutEquiv (n := n) hσ g : GL n S)) = g.map (algebraMap R S) := by
  rfl

end TauCeti

namespace AlgEquiv

open Matrix TauCeti

/-- Every element `inl δ * inr σ` over `σ ∈ Gal(k'/k)` in `GL_n(k') ⋊ Gal(k'/k)` is conjugate by
some `g : GL n k'` to an element `s₀` over `σ` whose `orderOf σ`-th power equals
`inl (γ.map (algebraMap k₀ k'))` for some `γ : GL n k₀`; in particular `γ.map (algebraMap k₀ k')`
is conjugate in `GL_n(k')` to `σ.shintaniNorm δ`. -/
theorem exists_conj_pow_orderOf_eq_map {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀]
    [Algebra k k'] [Algebra k₀ k'] [Fintype n] [DecidableEq n] [Finite k'] (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ) (δ : GL n k') :
    ∃ (g : GL n k') (s₀ : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')) (γ : GL n k₀),
      SemidirectProduct.inl g * s₀ * (SemidirectProduct.inl g)⁻¹ =
        SemidirectProduct.inl δ * SemidirectProduct.inr σ ∧
        s₀.right = σ ∧ s₀ ^ orderOf σ = SemidirectProduct.inl (γ.map (algebraMap k₀ k')) ∧
        IsConj (γ.map (algebraMap k₀ k')) (σ.shintaniNorm δ) := by
  obtain ⟨ρ, hρ, -⟩ :=
    exists_isTwistedRoot_glMapMulAut (n := n) (L := k') σ (by simp)
  obtain ⟨g, γ₀, hg⟩ := hρ.exists_inl_mul_mul_inv_eq
    (SemidirectProduct.inl δ * SemidirectProduct.inr σ) (by simp)
  let e := fixedSubgroupGlMapMulAutEquiv (n := n) (S := k') (G := k' ≃ₐ[k] k') (by simpa using hσ)
  let γ : GL n k₀ := e.symm γ₀
  have hγ : γ.map (algebraMap k₀ k') = (γ₀ : GL n k') := by
    rw [← coe_fixedSubgroupGlMapMulAutEquiv_apply (n := n) (S := k') (G := k' ≃ₐ[k] k')
      (by simpa using hσ) γ]
    exact congrArg Subtype.val (e.apply_symm_apply γ₀)
  have hpow : (SemidirectProduct.inl (ρ γ₀) * SemidirectProduct.inr σ :
      GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')) ^ orderOf σ =
      SemidirectProduct.inl (γ.map (algebraMap k₀ k')) := by
    rw [hρ.inl_mul_inr_pow_orderOf, hγ]
  have hconj : IsConj (γ.map (algebraMap k₀ k')) (σ.shintaniNorm δ) := by
    have hpow' := congrArg (· ^ orderOf σ) hg
    rw [conj_pow, hpow, σ.inl_mul_inr_pow_orderOf_eq_shintaniNorm,
      ← map_inv, ← map_mul, ← map_mul] at hpow'
    exact isConj_iff.mpr ⟨g, SemidirectProduct.inl_injective hpow'⟩
  exact ⟨g, SemidirectProduct.inl (ρ γ₀) * SemidirectProduct.inr σ, γ, hg, by simp, hpow, hconj⟩

/-- **Existence of Shintani norm classes.** For `σ ∈ Gal(k'/k)` with fixed field `k₀`, the Shintani
norm `Nm_σ(δ)` of every `δ ∈ GL_n(k')` is conjugate in `GL_n(k')` to an element of `GL_n(k₀)`. -/
theorem exists_isConj_map_shintaniNorm {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀]
    [Algebra k k'] [Algebra k₀ k'] [Fintype n] [DecidableEq n] [Finite k'] (σ : k' ≃ₐ[k] k')
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ) (δ : GL n k') :
    ∃ γ : GL n k₀, IsConj (γ.map (algebraMap k₀ k')) (σ.shintaniNorm δ) :=
  let ⟨_, _, γ, _, _, _, hconj⟩ := σ.exists_conj_pow_orderOf_eq_map hσ δ
  ⟨γ, hconj⟩

end AlgEquiv
