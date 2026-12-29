/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Hom
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Exact
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Rank
public import TauCeti.Data.ZMod.MulCastHom
import TauCeti.CategoryTheory.EqToHom

/-!
# The constant `p`-divisible group `ℚ_p/ℤ_p`

For a scheme `S` and `p ≥ 1`, the constant group schemes `(ℤ/p^v)_S`, with the homomorphisms
`(ℤ/p^v)_S ⟶ (ℤ/p^{v+1})_S` induced by multiplication by `p`, form a Barsotti–Tate group
`ℚ_p/ℤ_p` of height `1` (`TauCeti.AlgebraicGeometry.BarsottiTate.constQpZp`): the level
`(ℤ/p^v)_S` is finite étale of rank `p^v`, and it is the `p^v`-torsion of `(ℤ/p^{v+1})_S`,
because multiplication by `p` identifies `ℤ/p^v` with the `p^v`-torsion of `ℤ/p^{v+1}`. The name
reflects that `ℤ/p^v = p^{-v}ℤ_p/ℤ_p`, so that the union of the levels is `ℚ_p/ℤ_p`. Nothing is
assumed about `S`; in particular `p` need not be invertible on `S`. Its formation commutes with
base change (`TauCeti.AlgebraicGeometry.BarsottiTate.constQpZpBaseChangeIso`).

Together with `μ_{p^∞}` (`TauCeti.AlgebraicGeometry.BarsottiTate.muPInfty`), classically its
Cartier dual, it is one of the two standard examples of a `p`-divisible group of height `1`, and its
levels are étale (`TauCeti.AlgebraicGeometry.BarsottiTate.etale_constQpZp_level`).

## Main declarations

* `TauCeti.AlgebraicGeometry.BarsottiTate.constQpZp S p`: the Barsotti–Tate group `ℚ_p/ℤ_p` of
  height `1` over `S`, with levels `constQpZp_level` and transitions `constQpZp_transition_hom`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.etale_constQpZp_level`: its levels are étale.
* `TauCeti.AlgebraicGeometry.BarsottiTate.constQpZpBaseChangeIso`: the base change of `ℚ_p/ℤ_p`
  along `S' ⟶ S` is `ℚ_p/ℤ_p` over `S'`.

## References

* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.1.
* J. Stix, *A course on finite flat group schemes and `p`-divisible groups*, lecture notes,
  Heidelberg, 2012, §9.1.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj
open TauCeti.GroupScheme

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable (S : Scheme.{u}) (p : ℕ) [NeZero p]

/-- Multiplication by `p` from `ℤ/p^v` to `ℤ/p^{v+1}` (`ZMod.mulCastHom`), written
multiplicatively and in universe `u`: the homomorphism inducing the transitions of `ℚ_p/ℤ_p`. -/
noncomputable def constQpZpTransitionHom (v : ℕ) :
    Multiplicative (ULift.{u} (ZMod (p ^ v))) →* Multiplicative (ULift.{u} (ZMod (p ^ (v + 1)))) :=
  AddMonoidHom.toMultiplicative <| AddEquiv.ulift.symm.toAddMonoidHom.comp <|
    (ZMod.mulCastHom p (pow_succ p v).symm).comp AddEquiv.ulift.toAddMonoidHom

omit [NeZero p] in
/-- `constQpZpTransitionHom` is multiplication by `p` from `ℤ/p^v` to `ℤ/p^{v+1}`. -/
@[simp]
theorem down_toAdd_constQpZpTransitionHom (v : ℕ) (x : Multiplicative (ULift.{u} (ZMod (p ^ v)))) :
    (constQpZpTransitionHom p v x).toAdd.down =
      ZMod.mulCastHom p (pow_succ p v).symm x.toAdd.down :=
  (rfl)

/-- Multiplication by `p` from `ℤ/p^v` to `ℤ/p^{v+1}` is injective. -/
theorem constQpZpTransitionHom_injective (v : ℕ) :
    Function.Injective (constQpZpTransitionHom p v) := fun _ _ hab ↦
  AddEquiv.ulift.injective <| ZMod.mulCastHom_injective p (pow_succ p v).symm (NeZero.ne p) <|
    AddEquiv.ulift.symm.injective hab

/-- Multiplication by `p` identifies `ℤ/p^v` with the `p^v`-torsion of `ℤ/p^{v+1}`. -/
theorem range_constQpZpTransitionHom (v : ℕ) :
    (constQpZpTransitionHom p v).range = (zpowGroupHom ((p : ℤ) ^ v) :
      Multiplicative (ULift.{u} (ZMod (p ^ (v + 1)))) →* _).ker := by
  ext y
  -- `y` is a multiple of `p` exactly when it reduces to `0` modulo `p`, exactly when it is killed
  -- by `p ^ v`
  have key := ZMod.exact_mulCastHom_castHom p (pow_succ p v).symm (AddEquiv.ulift y.toAdd)
  rw [← ZMod.natCast_mul_eq_zero_iff p (pow_succ p v).symm (pow_ne_zero v (NeZero.ne p))] at key
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, zpowGroupHom_apply, ← toAdd_eq_zero, toAdd_zpow,
    ← AddEquiv.ulift.injective.eq_iff, map_zsmul, map_zero, zsmul_eq_mul, Int.cast_pow,
    Int.cast_natCast, ← Nat.cast_pow, key, Set.mem_range]
  -- `AddEquiv.ulift` is `ULift.down`, so both sides are `down_toAdd_constQpZpTransitionHom`
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.toAdd.down, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨.ofAdd (.up x), ?_⟩⟩
  · rw [← hx]
    exact (down_toAdd_constQpZpTransitionHom p v x).symm
  · rw [← Multiplicative.toAdd.injective.eq_iff, ← AddEquiv.ulift.injective.eq_iff, ← hx]
    exact down_toAdd_constQpZpTransitionHom p v _

/-- **The constant `p`-divisible group `ℚ_p/ℤ_p`** over `S`: the Barsotti–Tate group of height `1`
whose level `v` is the constant group scheme `(ℤ/p^v)_S`, with the homomorphisms induced by
multiplication by `p` as transitions. The definition is exposed so that its levels and transitions
are the constant group schemes and the induced homomorphisms without transport
(`constQpZp_level`, `constQpZp_transition_hom`). -/
@[expose]
noncomputable def constQpZp : BarsottiTate S p 1 where
  level v := FiniteFlatCommGroupScheme.constant S (Multiplicative (ULift.{u} (ZMod (p ^ v))))
  transition v := FiniteFlatCommGroupScheme.homMk (constantMap S (constQpZpTransitionHom p v))
  finrank_level v s := (finrank_constant S _ s).trans <| by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_ulift, ZMod.card,
      Nat.one_mul]
  isPullback_transition v := isPullback_constantMap_zpow_of_range_eq_ker S
    (constQpZpTransitionHom_injective p v) (range_constQpZpTransitionHom p v)

/-- The level `v` of `ℚ_p/ℤ_p` is the constant group scheme `(ℤ/p^v)_S`. -/
@[simp]
theorem constQpZp_level (v : ℕ) :
    (constQpZp S p).level v =
      FiniteFlatCommGroupScheme.constant S (Multiplicative (ULift.{u} (ZMod (p ^ v)))) :=
  (rfl)

/-- The transition `(ℤ/p^v)_S ⟶ (ℤ/p^{v+1})_S` of `ℚ_p/ℤ_p` is induced by multiplication by `p`. -/
theorem constQpZp_transition_hom (v : ℕ) :
    ((constQpZp S p).transition v).hom = constantMap S (constQpZpTransitionHom p v) :=
  (rfl)

/-- **The levels of `ℚ_p/ℤ_p` are étale** over `S`. -/
instance etale_constQpZp_level (v : ℕ) : Etale ((constQpZp S p).level v).structureMap := by
  rw [constQpZp_level, FiniteFlatCommGroupScheme.constant_structureMap]
  exact etale_constant S _

variable {S}

/-- **The formation of `ℚ_p/ℤ_p` commutes with base change**: the base change of `ℚ_p/ℤ_p` along
`f : S' ⟶ S` is `ℚ_p/ℤ_p` over `S'`, levelwise by the base change of `(ℤ/p^v)_S`. -/
noncomputable def constQpZpBaseChangeIso {S' : Scheme.{u}} (f : S' ⟶ S) :
    (constQpZp S p).baseChange f ≅ constQpZp S' p :=
  isoMk (fun v ↦ FiniteFlatCommGroupScheme.constantBaseChangeIso
      (Multiplicative (ULift.{u} (ZMod (p ^ v)))) f)
    fun v ↦ by
      -- the base-changed transition is the base change of the transition, up to the
      -- identifications `grpMk_baseChange` of the levels
      apply FiniteFlatCommGroupScheme.hom_ext
      rw [FiniteFlatCommGroupScheme.comp_hom, FiniteFlatCommGroupScheme.comp_hom,
        baseChange_transition, FiniteFlatCommGroupScheme.baseChangeFunctor_map_hom,
        FiniteFlatCommGroupScheme.constantBaseChangeIso_hom_hom,
        FiniteFlatCommGroupScheme.constantBaseChangeIso_hom_hom]
      have w := (TauCeti.eqToHom_conjugate_square
        ((FiniteFlatCommGroupScheme.constant S
          (Multiplicative (ULift.{u} (ZMod (p ^ v))))).grpMk_baseChange f)
        ((FiniteFlatCommGroupScheme.constant S
          (Multiplicative (ULift.{u} (ZMod (p ^ (v + 1)))))).grpMk_baseChange f) rfl rfl _ _ _ _).2
          (constantBaseChangeIso_hom_naturality f (constQpZpTransitionHom p v))
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at w
      exact w

/-- The level `v` of `constQpZpBaseChangeIso` is the base change of `(ℤ/p^v)_S`. -/
@[simp]
theorem constQpZpBaseChangeIso_hom_level {S' : Scheme.{u}} (f : S' ⟶ S) (v : ℕ) :
    (constQpZpBaseChangeIso p f).hom.level v =
      (FiniteFlatCommGroupScheme.constantBaseChangeIso
        (Multiplicative (ULift.{u} (ZMod (p ^ v)))) f).hom :=
  isoMk_hom_level _ _ v

end TauCeti.AlgebraicGeometry.BarsottiTate
