/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.ChevalleyRestriction
public import TauCeti.Algebra.Lie.Reductive.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.InvariantsProd
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.RingTheory.FiniteStability
import TauCeti.LinearAlgebra.SymmetricAlgebra.Noetherian
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# Chevalley's restriction theorem for a reductive Lie algebra

Let `L` be a finite-dimensional reductive Lie algebra over a field `K` of characteristic zero.
Through the central/derived splitting `TauCeti.centerDerivedEquiv : L ≃ z(L) × [L, L]`, the
transport of invariants along it (`TauCeti.SymmetricAlgebra.lieInvariantsCongr`) and the
invariants of a product with an abelian factor
(`TauCeti.SymmetricAlgebra.lieInvariantsProdEquiv`), the adjoint invariants are

`S(L)^L ≃ₐ S(z(L)) ⊗ S([L, L])^{[L, L]}` (`TauCeti.SymmetricAlgebra.reductiveLieInvariantsEquiv`).

For `K` algebraically closed and a Cartan subalgebra `H` of `[L, L]`, tensoring the identity of
`S(z(L))` with Chevalley's restriction isomorphism of the derived ideal
(`LieSubalgebra.lieChevalleyRestrictionIso`) gives **Chevalley's restriction isomorphism of `L`**,

`S(L)^L ≃ₐ S(z(L)) ⊗ S(H)^W` (`LieSubalgebra.reductiveLieChevalleyRestrictionIso`).

The restriction square `LieSubalgebra.map_val_reductiveLieChevalleyRestrictionIso_apply` says that
`LieSubalgebra.reductiveLieChevalleyRestrictionIso H`, followed by the inclusion of `S(H)^W`, is the
algebra map `TauCeti.reductiveCartanRestriction H`:
`S(L) ≃ S(z(L)) ⊗ S([L, L]) → S(z(L)) ⊗ S(H)`, `id ⊗` the map `TauCeti.lieCartanRestriction H`
induced by the Killing-orthogonal projection `[L, L] → H`. It is restriction of polynomial
functions from `L` to `z(L) × H` through identifications of symmetric algebras with polynomial
functions: the Killing identifications for `[L, L]` and `H`, as for `TauCeti.lieCartanRestriction`,
and any nondegenerate bilinear form on `z(L)`.

## Main definitions

* `TauCeti.SymmetricAlgebra.reductiveLieInvariantsEquiv`:
  `S(L)^L ≃ₐ S(z(L)) ⊗ S([L, L])^{[L, L]}`.
* `TauCeti.reductiveCartanRestriction`: the algebra map `S(L) → S(z(L)) ⊗ S(H)`,
  `id ⊗ TauCeti.lieCartanRestriction H` after the splitting.
* `LieSubalgebra.reductiveLieChevalleyRestrictionIso`: `S(L)^L ≃ₐ S(z(L)) ⊗ S(H)^W`.

## Main results

* `SymmetricAlgebra.reductiveLieInvariantsEquiv_symm_tmul`: the inverse on `a ⊗ q` is the
  product of the images of `a ∈ S(z(L))` and `q ∈ S([L, L])^{[L, L]}` in `S(L)`.
* `TauCeti.reductiveCartanRestriction_ι`: the restriction on a generator.
* `LieSubalgebra.reductiveLieChevalleyRestrictionIso_apply`: the isomorphism is
  `id ⊗ lieChevalleyRestrictionIso` after `reductiveLieInvariantsEquiv`.
* `LieSubalgebra.map_val_reductiveLieChevalleyRestrictionIso_apply`: the restriction square.
* `LieSubalgebra.reductiveCartanRestriction_reductiveLieChevalleyRestrictionIso_symm_apply`: the
  restriction of the invariant corresponding to `y` is `y`.
* `LieSubalgebra.reductiveLieChevalleyRestrictionIso_symm_tmul`: the inverse on `a ⊗ q` is the
  product of `a` and the invariant of the derived ideal restricting to `q`.
* `TauCeti.exists_algHom_comp_reductiveCartanRestriction_eq`: an equivariant surjection from `L`
  onto a reductive subalgebra containing `z(L) ⊕ H` is compatible with the restrictions of the two
  symmetric algebras to their Cartan subalgebras.
* `LieSubalgebra.reductiveCartanRestriction_comp_val_injective`: the restriction
  `S(L)^L → S(z(L)) ⊗ S(H)` is injective if `H` is a splitting Cartan subalgebra of `[L, L]`.
* `LieSubalgebra.finite_reductiveCartanRestriction_comp_val`: for `K` algebraically closed, this
  restriction is finite.
* `TauCeti.SymmetricAlgebra.isNoetherianRing_lieInvariants`: for `K` algebraically closed,
  `S(L)^L` is a Noetherian ring.

## References

* J. Dixmier, *Enveloping Algebras*, AMS GSM 11 (1996), §1.6, for reductive Lie algebras, and
  §7.3, for Chevalley's restriction theorem.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §23.1, for
  Chevalley's restriction theorem in the semisimple case.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

open _root_.SymmetricAlgebra

section Reductive

variable (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasCentralRadical K L]

open LieAlgebra

/-- **The adjoint invariants of a reductive Lie algebra**,
`S(L)^L ≃ₐ S(z(L)) ⊗ S([L, L])^{[L, L]}`: transport along the central/derived splitting
`L ≃ z(L) × [L, L]` followed by the invariants of a product with an abelian factor. -/
noncomputable def reductiveLieInvariantsEquiv :
    lieInvariants K L L ≃ₐ[K]
      SymmetricAlgebra K (center K L) ⊗[K] lieInvariants K (derivedSeries K L 1)
        (derivedSeries K L 1) :=
  (lieInvariantsCongr K (TauCeti.centerDerivedEquiv K L)).trans
    (lieInvariantsProdEquiv K (center K L) (derivedSeries K L 1))

variable {K L}

/-- The inverse of `reductiveLieInvariantsEquiv` on `a ⊗ q` is the product of the images of
`a ∈ S(z(L))` and `q ∈ S([L, L])^{[L, L]}` in `S(L)`, along the inclusions. -/
@[simp]
theorem _root_.SymmetricAlgebra.reductiveLieInvariantsEquiv_symm_tmul
    (a : SymmetricAlgebra K (center K L))
    (q : lieInvariants K (derivedSeries K L 1) (derivedSeries K L 1)) :
    ((reductiveLieInvariantsEquiv K L).symm (a ⊗ₜ[K] q) : SymmetricAlgebra K L) =
      map K (center K L).incl.toLinearMap a *
        map K (derivedSeries K L 1).incl.toLinearMap (q : SymmetricAlgebra K _) := by
  simp only [reductiveLieInvariantsEquiv, AlgEquiv.symm_trans_apply,
    coe_lieInvariantsCongr_symm_apply, coe_lieInvariantsProdEquiv_symm_apply,
    lieInvariantsProdHom_tmul, map_mul, ← AlgHom.comp_apply, map_comp_map]
  -- on generators, `centerDerivedEquiv⁻¹ ∘ inl` and `∘ inr` are the inclusions; `incl` is kept
  -- pointwise so that `LieIdeal.incl_apply` closes both goals
  congr 2 <;> ext x <;> simp [-LieIdeal.incl_coe]

/-- `reductiveLieInvariantsEquiv`, followed by the inclusion of `S([L, L])^{[L, L]}`, is
`S(L) ≃ S(z(L) × [L, L]) ≃ S(z(L)) ⊗ S([L, L])`. -/
@[simp]
theorem map_val_reductiveLieInvariantsEquiv_apply (p : lieInvariants K L L) :
    Algebra.TensorProduct.map (AlgHom.id K _)
        (lieInvariants K (derivedSeries K L 1) (derivedSeries K L 1)).val
        (reductiveLieInvariantsEquiv K L p) =
      prodEquiv K (center K L) (derivedSeries K L 1)
        (map K (TauCeti.centerDerivedEquiv K L).toLinearMap p) := by
  rw [← coe_lieInvariantsCongr_apply, ← lieInvariantsProdHom_lieInvariantsProdEquiv,
    prodEquiv_lieInvariantsProdHom, reductiveLieInvariantsEquiv, AlgEquiv.trans_apply]

end Reductive

end TauCeti.SymmetricAlgebra

namespace TauCeti

open LieAlgebra TauCeti.SymmetricAlgebra

variable {K : Type*} [Field K] [CharZero K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L]
  (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra]

/-- The algebra map `S(L) → S(z(L)) ⊗ S(H)`: the splitting `S(L) ≃ S(z(L)) ⊗ S([L, L])` induced by
`L ≃ z(L) × [L, L]`, followed by `id ⊗ TauCeti.lieCartanRestriction H`, the map
`S([L, L]) → S(H)` induced by the Killing-orthogonal projection `[L, L] → H`. Through the Killing
identifications for `[L, L]` and `H` and any nondegenerate bilinear form on `z(L)`, it is
restriction of polynomial functions from `L` to `z(L) × H`. -/
noncomputable def reductiveCartanRestriction :
    _root_.SymmetricAlgebra K L →ₐ[K] _root_.SymmetricAlgebra K (center K L) ⊗[K]
      _root_.SymmetricAlgebra K H :=
  (Algebra.TensorProduct.map (AlgHom.id K _) (lieCartanRestriction H)).comp
    ((_root_.SymmetricAlgebra.prodEquiv K (center K L) (derivedSeries K L 1)).toAlgHom.comp
      (_root_.SymmetricAlgebra.map K (centerDerivedEquiv K L).toLinearMap))

/-- `reductiveCartanRestriction H` is `id ⊗ lieCartanRestriction H` after
`S(L) ≃ S(z(L)) ⊗ S([L, L])`. -/
theorem reductiveCartanRestriction_apply (p : _root_.SymmetricAlgebra K L) :
    reductiveCartanRestriction H p =
      Algebra.TensorProduct.map (AlgHom.id K _) (lieCartanRestriction H)
        (_root_.SymmetricAlgebra.prodEquiv K (center K L) (derivedSeries K L 1)
          (_root_.SymmetricAlgebra.map K (centerDerivedEquiv K L).toLinearMap p)) :=
  (rfl)

/-- `reductiveCartanRestriction H` sends the generator `x` to `z ⊗ 1 + 1 ⊗ π d`, where `(z, d)` is
the central/derived splitting of `x` and `π : [L, L] → H` is the Killing-orthogonal projection. -/
@[simp]
theorem reductiveCartanRestriction_ι (x : L) :
    reductiveCartanRestriction H (_root_.SymmetricAlgebra.ι K L x) =
      _root_.SymmetricAlgebra.ι K (center K L) (centerDerivedEquiv K L x).1 ⊗ₜ 1 +
        1 ⊗ₜ _root_.SymmetricAlgebra.ι K H
          (killingCartanProjection H (centerDerivedEquiv K L x).2) := by
  simp [reductiveCartanRestriction_apply]

/-- The restriction of `S(L)` to the Cartan subalgebra `z(L) ⊕ H` is onto. -/
theorem reductiveCartanRestriction_surjective :
    Function.Surjective (reductiveCartanRestriction H) :=
  (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
    (lieCartanRestriction_surjective H)).comp <|
    (AlgEquiv.surjective _).comp <| (SymmetricAlgebra.map_surjective_iff K _).mpr
      (centerDerivedEquiv K L).surjective

/-- The restriction to the Cartan subalgebra `z(L) ⊕ H` vanishes on brackets with its elements. -/
theorem reductiveCartanRestriction_ι_lie_eq_zero {c : L} (hc : derivedSeriesProj K L c ∈ H)
    (x : L) :
    reductiveCartanRestriction H (_root_.SymmetricAlgebra.ι K L ⁅c, x⁆) = 0 := by
  have h : centerDerivedEquiv K L ⁅c, x⁆ =
      (0, ⁅derivedSeriesProj K L c, derivedSeriesProj K L x⁆) := by
    rw [LieEquiv.map_lie, derivedSeriesProj_apply, derivedSeriesProj_apply]
    rw [LieAlgebra.Prod.bracket_apply, trivial_lie_zero]
  have h0 : killingCartanProjection H ⁅derivedSeriesProj K L c, derivedSeriesProj K L x⁆ = 0 :=
    killingCartanProjection_eq_zero_iff_mem_span_lie.2 (Submodule.subset_span ⟨⟨_, hc⟩, _, rfl⟩)
  rw [reductiveCartanRestriction_ι, h, h0]
  simp

section Subalgebra

variable {H} {S : LieSubalgebra K L} [HasCentralRadical K S]
  {H' : LieSubalgebra K (derivedSeries K S 1)} [H'.IsCartanSubalgebra]

/-- Let `p : L → S` be an `S`-equivariant linear map to a subalgebra `S` containing the Cartan
subalgebra `z(L) ⊕ H` of `L`, and `H'` a Cartan subalgebra of `[S, S]` such that `z(S) ⊕ H'`
contains `z(L) ⊕ H`. Then `p` followed by the restriction to `z(S) ⊕ H'` vanishes on the elements
of `[L, L]` on which the projection to `H` does. -/
private theorem reductiveCartanRestriction_ι_eq_zero_of_killingCartanProjection_eq_zero
    (hS : H.comap (derivedSeriesProj K L) ≤ S)
    (hH' : (H.comap (derivedSeriesProj K L)).comap S.incl ≤ H'.comap (derivedSeriesProj K S))
    {p : L →ₗ[K] S} (hpl : ∀ (s : S) (x : L), p ⁅(s : L), x⁆ = ⁅s, p x⁆)
    {d : derivedSeries K L 1} (hd : killingCartanProjection H d = 0) :
    reductiveCartanRestriction H' (_root_.SymmetricAlgebra.ι K S (p d)) = 0 := by
  replace hd := killingCartanProjection_eq_zero_iff_mem_span_lie.1 hd
  induction hd using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨c, d, rfl⟩ := hx
    have hc : ((c : derivedSeries K L 1) : L) ∈ H.comap (derivedSeriesProj K L) := by
      rw [LieSubalgebra.mem_comap, derivedSeriesProj_derivedSeries]
      exact c.property
    rw [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, hpl ⟨_, hS hc⟩]
    exact reductiveCartanRestriction_ι_lie_eq_zero H' (hH' hc) (p d)
  | zero => simp
  | add x y _ _ hx hy => rw [LieSubmodule.coe_add, map_add, map_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [LieSubmodule.coe_smul, map_smul, map_smul, map_smul, hx, smul_zero]

variable (H H') in
/-- **Compatibility of the restrictions to a common Cartan subalgebra.** Let `S` be a reductive
subalgebra of `L` containing the Cartan subalgebra `z(L) ⊕ H` of `L`, and `H'` a Cartan subalgebra
of `[S, S]` such that `z(S) ⊕ H'` contains `z(L) ⊕ H`. For an `S`-equivariant linear surjection
`p : L → S`, the restrictions of `S(L)` and `S(S)` to the Cartan subalgebras are intertwined by
`S(p) : S(L) → S(S)` and a surjective algebra homomorphism. -/
theorem exists_algHom_comp_reductiveCartanRestriction_eq
    (hS : H.comap (derivedSeriesProj K L) ≤ S)
    (hH' : (H.comap (derivedSeriesProj K L)).comap S.incl ≤ H'.comap (derivedSeriesProj K S))
    (p : L →ₗ[K] S) (hp : Function.Surjective p)
    (hpl : ∀ (s : S) (x : L), p ⁅(s : L), x⁆ = ⁅s, p x⁆) :
    ∃ θ : _root_.SymmetricAlgebra K (center K L) ⊗[K] _root_.SymmetricAlgebra K H →ₐ[K]
        _root_.SymmetricAlgebra K (center K S) ⊗[K] _root_.SymmetricAlgebra K H',
      Function.Surjective θ ∧ θ.comp (reductiveCartanRestriction H) =
        (reductiveCartanRestriction H').comp (_root_.SymmetricAlgebra.map K p) := by
  let j : center K L × H →ₗ[K] L := (center K L).toSubmodule.subtype.coprod
    ((derivedSeries K L 1).toSubmodule.subtype ∘ₗ H.incl.toLinearMap)
  let ρ := (reductiveCartanRestriction H').comp (_root_.SymmetricAlgebra.map K p)
  let θ := (ρ.comp (_root_.SymmetricAlgebra.map K j)).comp
    (_root_.SymmetricAlgebra.prodEquiv K (center K L) H).symm.toAlgHom
  have hθ (z : center K L) (c : H) : θ (_root_.SymmetricAlgebra.ι K _ z ⊗ₜ 1 +
      1 ⊗ₜ _root_.SymmetricAlgebra.ι K _ c) =
      ρ (_root_.SymmetricAlgebra.ι K L ((z : L) + ((c : derivedSeries K L 1) : L))) := by
    rw [← _root_.SymmetricAlgebra.prodEquiv_ι (R := K) (M := center K L) (N := H) (z, c)]
    simp [θ, j]
  have hcomp : θ.comp (reductiveCartanRestriction H) = ρ := by
    refine _root_.SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ ?_)
    let c := killingCartanProjection H (derivedSeriesProj K L x)
    have hd : killingCartanProjection H (derivedSeriesProj K L x - c) = 0 := by
      rw [map_sub, killingCartanProjection_coe, sub_self]
    have hx : x = ((centerDerivedEquiv K L x).1 + ((c : derivedSeries K L 1) : L)) +
        ((derivedSeriesProj K L x - c : derivedSeries K L 1) : L) := by
      conv_lhs => rw [← centerDerivedEquiv_fst_add_derivedSeriesProj K L x]
      rw [LieSubmodule.coe_sub]
      abel
    have h : ρ (_root_.SymmetricAlgebra.ι K L x) = ρ (_root_.SymmetricAlgebra.ι K L
        ((centerDerivedEquiv K L x).1 + ((c : derivedSeries K L 1) : L))) := by
      conv_lhs => rw [hx, map_add, map_add]
      rw [add_eq_left, AlgHom.comp_apply, _root_.SymmetricAlgebra.map_apply_ι]
      exact reductiveCartanRestriction_ι_eq_zero_of_killingCartanProjection_eq_zero hS hH' hpl hd
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_ofClass, LinearMap.coe_ofClass,
      AlgHom.comp_apply, reductiveCartanRestriction_ι, ← derivedSeriesProj_apply, hθ, h]
  refine ⟨θ, Function.Surjective.of_comp (g := reductiveCartanRestriction H) ?_, hcomp⟩
  rw [← AlgHom.coe_comp, hcomp, AlgHom.coe_comp]
  exact (reductiveCartanRestriction_surjective H').comp
    ((SymmetricAlgebra.map_surjective_iff K p).mpr hp)

end Subalgebra

end TauCeti

namespace LieSubalgebra

open LieAlgebra TauCeti TauCeti.SymmetricAlgebra

variable {K : Type*} [Field K] [CharZero K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L]
  (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra]

/-- **The restriction to a Cartan subalgebra is injective on the invariants** of a reductive Lie
algebra over a field of characteristic zero, for a splitting Cartan subalgebra `H` of `[L, L]`. -/
theorem reductiveCartanRestriction_comp_val_injective
    [LieModule.IsTriangularizable K H (derivedSeries K L 1)] :
    Function.Injective ((reductiveCartanRestriction H).comp (lieInvariants K L L).val) := by
  have h : (reductiveCartanRestriction H).comp (lieInvariants K L L).val =
      (Algebra.TensorProduct.map (AlgHom.id K _) ((lieCartanRestriction H).comp
        (lieInvariants K (derivedSeries K L 1) (derivedSeries K L 1)).val)).comp
          (reductiveLieInvariantsEquiv K L).toAlgHom := by
    refine AlgHom.ext fun p ↦ ?_
    rw [AlgHom.comp_apply, Subalgebra.val_apply, reductiveCartanRestriction_apply,
      ← map_val_reductiveLieInvariantsEquiv_apply, ← AlgHom.comp_apply,
      ← Algebra.TensorProduct.map_id_comp, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  rw [h, AlgHom.coe_comp]
  exact (Algebra.TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id
    fun p q hpq ↦ Subtype.ext (lieCartanRestriction_injOn_lieInvariants H p.property q.property
      hpq)).comp (reductiveLieInvariantsEquiv K L).injective

variable [IsAlgClosed K]

/-- **Chevalley's restriction isomorphism of a reductive Lie algebra**,
`S(L)^L ≃ₐ S(z(L)) ⊗ S(H)^W`: `reductiveLieInvariantsEquiv` followed by the identity of `S(z(L))`
tensored with Chevalley's restriction isomorphism `S([L, L])^{[L, L]} ≃ S(H)^W` of the derived
ideal. -/
noncomputable def reductiveLieChevalleyRestrictionIso :
    lieInvariants K L L ≃ₐ[K] _root_.SymmetricAlgebra K (center K L) ⊗[K] linearInvariants H :=
  (reductiveLieInvariantsEquiv K L).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl H.lieChevalleyRestrictionIso)

/-- Chevalley's restriction isomorphism of `L` is the identity of `S(z(L))` tensored with
Chevalley's restriction isomorphism of the derived ideal, after `reductiveLieInvariantsEquiv`. -/
theorem reductiveLieChevalleyRestrictionIso_apply (p : lieInvariants K L L) :
    H.reductiveLieChevalleyRestrictionIso p =
      Algebra.TensorProduct.congr
        (AlgEquiv.refl : _root_.SymmetricAlgebra K (center K L) ≃ₐ[K] _)
        H.lieChevalleyRestrictionIso (reductiveLieInvariantsEquiv K L p) :=
  (rfl)

/-- **The restriction square**: Chevalley's restriction isomorphism of `L`, followed by the
inclusion of `S(H)^W`, is `TauCeti.reductiveCartanRestriction H`. -/
@[simp]
theorem map_val_reductiveLieChevalleyRestrictionIso_apply (p : lieInvariants K L L) :
    Algebra.TensorProduct.map (AlgHom.id K _) (linearInvariants H).val
        (H.reductiveLieChevalleyRestrictionIso p) =
      reductiveCartanRestriction H p := by
  rw [reductiveCartanRestriction_apply, ← map_val_reductiveLieInvariantsEquiv_apply,
    reductiveLieChevalleyRestrictionIso, AlgEquiv.trans_apply]
  generalize reductiveLieInvariantsEquiv K L p = y
  induction y using TensorProduct.inductionOn with
  | tmul a q => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']

/-- **The restriction square, inverted**: restricting the invariant of `L` corresponding to
`y ∈ S(z(L)) ⊗ S(H)^W` along `TauCeti.reductiveCartanRestriction H` gives back `y`, included in
`S(z(L)) ⊗ S(H)`. -/
@[simp]
theorem reductiveCartanRestriction_reductiveLieChevalleyRestrictionIso_symm_apply
    (y : _root_.SymmetricAlgebra K (center K L) ⊗[K] linearInvariants H) :
    reductiveCartanRestriction H
        (H.reductiveLieChevalleyRestrictionIso.symm y : _root_.SymmetricAlgebra K L) =
      Algebra.TensorProduct.map (AlgHom.id K _) (linearInvariants H).val y := by
  rw [← map_val_reductiveLieChevalleyRestrictionIso_apply, AlgEquiv.apply_symm_apply]

/-- The inverse of Chevalley's restriction isomorphism of `L` on `a ⊗ q` is the product of the
image of `a ∈ S(z(L))` and of the invariant of `[L, L]` restricting to `q`, in `S(L)`. -/
@[simp]
theorem reductiveLieChevalleyRestrictionIso_symm_tmul
    (a : _root_.SymmetricAlgebra K (center K L)) (q : linearInvariants H) :
    (H.reductiveLieChevalleyRestrictionIso.symm (a ⊗ₜ[K] q) : _root_.SymmetricAlgebra K L) =
      _root_.SymmetricAlgebra.map K (center K L).incl.toLinearMap a *
        _root_.SymmetricAlgebra.map K (derivedSeries K L 1).incl.toLinearMap
          (H.lieChevalleyRestrictionIso.symm q :
            _root_.SymmetricAlgebra K (derivedSeries K L 1)) := by
  simp [reductiveLieChevalleyRestrictionIso]

/-- The restriction to `S(z(L)) ⊗ S(H)` of the invariants is Chevalley's restriction isomorphism
followed by the inclusion of `S(z(L)) ⊗ S(H)^W`. -/
theorem reductiveCartanRestriction_comp_val :
    (reductiveCartanRestriction H).comp (lieInvariants K L L).val =
      (Algebra.TensorProduct.map (AlgHom.id K _) (linearInvariants H).val).comp
        H.reductiveLieChevalleyRestrictionIso.toAlgHom :=
  AlgHom.ext fun p ↦ by simp

/-- **The functions on a Cartan subalgebra are finite over the invariants** of a reductive Lie
algebra over an algebraically closed field of characteristic zero: `S(z(L)) ⊗ S(H)` is a finite
module over `S(L)^L`, through the restriction. -/
theorem finite_reductiveCartanRestriction_comp_val :
    ((reductiveCartanRestriction H).comp (lieInvariants K L L).val).Finite := by
  rw [reductiveCartanRestriction_comp_val]
  have hW : (linearInvariants H).val.Finite :=
    RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite (linearInvariants H) _))
  exact (RingHom.Finite.tensorProductMap (AlgHom.Finite.id K _) hW).comp
      H.reductiveLieChevalleyRestrictionIso.toRingEquiv.finite

end LieSubalgebra

namespace TauCeti.SymmetricAlgebra

open LieAlgebra

/-- **The invariants of a reductive Lie algebra are a Noetherian ring**, over an algebraically
closed field of characteristic zero. -/
instance isNoetherianRing_lieInvariants {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L] :
    IsNoetherianRing (lieInvariants K L L) := by
  obtain ⟨H, _⟩ := exists_isCartanSubalgebra_engel K (derivedSeries K L 1)
  have : Algebra.FiniteType (_root_.SymmetricAlgebra K (center K L))
      (_root_.SymmetricAlgebra K (center K L) ⊗[K]
        linearInvariants (LieSubalgebra.engel K H)) := Algebra.FiniteType.baseChange _
  have := Algebra.FiniteType.isNoetherianRing (_root_.SymmetricAlgebra K (center K L))
    (_root_.SymmetricAlgebra K (center K L) ⊗[K] linearInvariants (LieSubalgebra.engel K H))
  exact isNoetherianRing_of_ringEquiv _
    (LieSubalgebra.engel K H).reductiveLieChevalleyRestrictionIso.symm.toRingEquiv

end TauCeti.SymmetricAlgebra
