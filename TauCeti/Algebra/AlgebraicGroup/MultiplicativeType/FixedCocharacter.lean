/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.Algebra.Group.Hom.Lift

/-!
# Rational points and the cocharacters fixed by an automorphism

Let `L` be a domain over a commutative ring `k`, let `σ` be an automorphism of `L` over `k`, and let
`T = Spec H` be an affine group over `k` which becomes diagonalizable over `L`, with character group
`X` over `L`. Let `o : Lˣ → ℤ` be a `σ`-invariant homomorphism, for instance a normalized valuation.
The cocharacter `χ ↦ o (χ(t))` of a point `t` in `T(k)` is fixed by `σ`. This file studies the
resulting homomorphism from `T(k)` to the group `Hom(X, ℤ)^σ` of fixed cocharacters.

If `k` is the fixed ring of `σ` and `u` in `kˣ` satisfies `o u = 1`, then for a fixed cocharacter
`λ` the point `λ(u)` is rational, and `λ ↦ λ(u)` is a section of this homomorphism.

The group of fixed cocharacters is written multiplicatively, because it is the character group of a
diagonalizable group. If `T` is a torus, this is the group scheme of coinvariants of `σ` on the dual
torus: the quotient, as a group scheme, of the torus with character group `Hom(X, ℤ)` by the image
of `y ↦ y / σ(y)`.

## Main definitions

* `TauCeti.MultiplicativeType.fixedCocharacters`: the group of cocharacters fixed by `σ`.
* `TauCeti.MultiplicativeType.fixedCocharactersMap`: functoriality in the group.
* `TauCeti.MultiplicativeType.fixedCocharacterOfPoint`: the homomorphism from `T(k)` to the group of
  fixed cocharacters given by `o`.
* `TauCeti.MultiplicativeType.pointOfFixedCocharacter`: the rational point `λ(u)`.

## Main results

* `TauCeti.MultiplicativeType.fixedCocharacterOfPoint_pointOfFixedCocharacter`: the section.
* `TauCeti.MultiplicativeType.fixedCocharacterOfPoint_mapDomain`,
  `TauCeti.MultiplicativeType.mapDomain_pointOfFixedCocharacter`: naturality in the group.
* `TauCeti.MultiplicativeType.fixedCocharacterOfPoint_eq_one_iff`: the kernel consists of the points
  `t` with `o (χ(t)) = 0` for all characters `χ`.
* `TauCeti.MultiplicativeType.fixedCocharacters_eq_top_of_smul_eq`,
  `TauCeti.MultiplicativeType.fixedCocharacters_eq_bot_of_smul_eq_inv`: all cocharacters are fixed
  if `σ` acts trivially on `X`, and only the trivial one is if `σ` acts by inversion.
* `TauCeti.MultiplicativeType.mem_fixedCocharacters_iff_of_swap`,
  `TauCeti.MultiplicativeType.fixedCocharactersMulEquivOfSwap`: if `X` is `ℤ²` and `σ`
  exchanges the coordinates, the fixed cocharacters are the diagonal of `ℤ²`, which is infinite
  cyclic.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Ann. of
  Math. 183 (2016), §2.9.
* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§6, 9.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

section Fixed

variable {k L : Type*} (H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

/-- The group of cocharacters over `L` fixed by an automorphism `σ` of `L` over `k`, written
multiplicatively. -/
noncomputable abbrev fixedCocharacters (σ : L ≃ₐ[k] L) :
    Subgroup (Multiplicative (CocharacterGroup k L H)) :=
  fixedSubgroup (cocharacterAut H σ).toMultiplicative.toMonoidHom

variable {H} {σ : L ≃ₐ[k] L}

/-- A cocharacter is fixed by `σ` exactly when the additive automorphism `cocharacterAut H σ` fixes
it. -/
theorem mem_fixedCocharacters_iff {l : Multiplicative (CocharacterGroup k L H)} :
    l ∈ fixedCocharacters H σ ↔ cocharacterAut H σ l.toAdd = l.toAdd :=
  mem_fixedSubgroup.trans Multiplicative.toAdd.injective.eq_iff.symm

/-- A cocharacter is fixed by `σ` exactly when it has the same pairing with `σ χ` as with `χ`, for
every character `χ`. -/
theorem mem_fixedCocharacters_iff_forall {l : Multiplicative (CocharacterGroup k L H)} :
    l ∈ fixedCocharacters H σ ↔
      ∀ χ : CharacterGroup k L H, l.toAdd (.ofMul (σ • χ)) = l.toAdd (.ofMul χ) := by
  rw [mem_fixedCocharacters_iff, eq_comm, ← AddEquiv.symm_apply_eq, LinearMap.ext_iff]
  simp [Additive.forall]

/-- If `σ` acts trivially on the characters, every cocharacter is fixed. -/
theorem fixedCocharacters_eq_top_of_smul_eq (h : ∀ χ : CharacterGroup k L H, σ • χ = χ) :
    fixedCocharacters H σ = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun _ ↦ mem_fixedCocharacters_iff_forall.mpr fun χ ↦ by rw [h]

/-- If `σ` acts on the characters by inversion, only the trivial cocharacter is fixed. -/
theorem fixedCocharacters_eq_bot_of_smul_eq_inv (h : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹) :
    fixedCocharacters H σ = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun l hl ↦
    Multiplicative.toAdd.injective (LinearMap.ext fun χ ↦ ?_)
  rw [mem_fixedCocharacters_iff, cocharacterAut_eq_neg_of_smul_eq_inv h, AddEquiv.neg_apply] at hl
  exact self_eq_neg.mp (DFunLike.congr_fun hl χ).symm

section Swap

variable (c : CharacterGroup k L H ≃* Multiplicative ℤ × Multiplicative ℤ)

/-- A cocharacter of a group with character group `ℤ²` is given by its values on the two coordinate
characters. -/
private theorem toAdd_apply_ofMul_eq_add (l : Multiplicative (CocharacterGroup k L H))
    (χ : CharacterGroup k L H) :
    l.toAdd (.ofMul χ) = (c χ).1.toAdd * l.toAdd (.ofMul (c.symm (.ofAdd 1, 1))) +
      (c χ).2.toAdd * l.toAdd (.ofMul (c.symm (1, .ofAdd 1))) := by
  have hχ : χ = c.symm (.ofAdd 1, 1) ^ (c χ).1.toAdd * c.symm (1, .ofAdd 1) ^ (c χ).2.toAdd :=
    c.injective (by ext <;> simp [← ofAdd_zsmul])
  conv_lhs => rw [hχ]
  simp only [ofMul_mul, ofMul_zpow, map_add, map_zsmul, smul_eq_mul]

variable (hc : ∀ χ, c (σ • χ) = (c χ).swap)

include hc

/-- If `σ` exchanges the two coordinates of the character group `ℤ²`, the fixed cocharacters are
those which take the same value on the two coordinate characters. -/
theorem mem_fixedCocharacters_iff_of_swap {l : Multiplicative (CocharacterGroup k L H)} :
    l ∈ fixedCocharacters H σ ↔
      l.toAdd (.ofMul (c.symm (.ofAdd 1, 1))) = l.toAdd (.ofMul (c.symm (1, .ofAdd 1))) := by
  rw [mem_fixedCocharacters_iff_forall]
  refine ⟨fun h ↦ ?_, fun h χ ↦ ?_⟩
  · have hσ : σ • c.symm (1, .ofAdd 1) = c.symm (.ofAdd 1, 1) := c.injective (by simp [hc])
    rw [← hσ, h]
  · rw [toAdd_apply_ofMul_eq_add c l (σ • χ), toAdd_apply_ofMul_eq_add c l χ, hc, h,
      Prod.fst_swap, Prod.snd_swap, add_comm]

/-- If `σ` exchanges the two coordinates, evaluation at the first coordinate character is a
bijection from the fixed cocharacters to `ℤ`. -/
private theorem bijective_eval_coordinate :
    Function.Bijective (((MonoidHom.eval (c.symm (.ofAdd 1, 1))).comp
      MonoidHom.intDualMulEquiv.symm.toMonoidHom).comp (fixedCocharacters H σ).subtype) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun l hl ↦ ?_, fun n ↦ ?_⟩
  · have h₀ : l.val.toAdd (.ofMul (c.symm (.ofAdd 1, 1))) = 0 := by simpa using hl
    refine Subtype.ext (Multiplicative.toAdd.injective (LinearMap.ext fun χ ↦ ?_))
    rw [← ofMul_toMul χ, toAdd_apply_ofMul_eq_add c,
      ← (mem_fixedCocharacters_iff_of_swap c hc).mp l.property, h₀]
    simp
  · -- The diagonal cocharacter with both coordinates `n`.
    exact ⟨⟨MonoidHom.intDualMulEquiv
        (((zpowersHom _ n).comp (MonoidHom.fst _ _ * MonoidHom.snd _ _)).comp c.toMonoidHom),
      (mem_fixedCocharacters_iff_of_swap c hc).mpr (by simp)⟩, by simp⟩

/-- If `σ` exchanges the two coordinates of the character group `ℤ²`, the group of fixed
cocharacters is infinite cyclic: a fixed cocharacter is given by its value on the first coordinate
character. -/
noncomputable def fixedCocharactersMulEquivOfSwap : fixedCocharacters H σ ≃* Multiplicative ℤ :=
  .ofBijective _ (bijective_eval_coordinate c hc)

@[simp]
theorem fixedCocharactersMulEquivOfSwap_apply (l : fixedCocharacters H σ) :
    fixedCocharactersMulEquivOfSwap c hc l =
      .ofAdd ((l : Multiplicative (CocharacterGroup k L H)).toAdd
        (.ofMul (c.symm (.ofAdd 1, 1)))) := by
  simp [fixedCocharactersMulEquivOfSwap]

/-- The fixed cocharacter which corresponds to `n` is `n` times the sum of the two coordinates. -/
@[simp]
theorem toAdd_fixedCocharactersMulEquivOfSwap_symm_apply_ofMul (n : Multiplicative ℤ)
    (χ : CharacterGroup k L H) :
    ((fixedCocharactersMulEquivOfSwap c hc).symm n :
        Multiplicative (CocharacterGroup k L H)).toAdd (.ofMul χ) =
      ((c χ).1.toAdd + (c χ).2.toAdd) * n.toAdd := by
  obtain ⟨l, rfl⟩ := (fixedCocharactersMulEquivOfSwap c hc).surjective n
  rw [MulEquiv.symm_apply_apply, toAdd_apply_ofMul_eq_add c,
    ← (mem_fixedCocharacters_iff_of_swap c hc).mp l.property, ← add_mul,
    fixedCocharactersMulEquivOfSwap_apply, toAdd_ofAdd]

end Swap

section Map

variable {H' H'' : Type*} [CommSemiring H'] [HopfAlgebra k H'] [CommSemiring H'']
  [HopfAlgebra k H'']

/-- The map on fixed cocharacters induced by a morphism `φ : H →ₐc[k] H'` of coordinate rings, that
is, by a morphism of affine groups from `Spec H'` to `Spec H`. -/
noncomputable def fixedCocharactersMap (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) :
    fixedCocharacters H' σ →* fixedCocharacters H σ :=
  (cocharacterMap L φ).toAddMonoidHom.toMultiplicative.fixedSubgroupMap <| MonoidHom.ext fun l ↦
    congrArg Multiplicative.ofAdd (cocharacterMap_cocharacterAut φ σ l.toAdd)

@[simp]
theorem toAdd_coe_fixedCocharactersMap (φ : H →ₐc[k] H') (l : fixedCocharacters H' σ) :
    (fixedCocharactersMap φ σ l : Multiplicative (CocharacterGroup k L H)).toAdd =
      cocharacterMap L φ (l : Multiplicative (CocharacterGroup k L H')).toAdd := by
  rw [fixedCocharactersMap, MonoidHom.coe_fixedSubgroupMap_apply,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe]

variable (H σ) in
/-- The identity of the coordinate ring induces the identity on fixed cocharacters. -/
@[simp]
theorem fixedCocharactersMap_id : fixedCocharactersMap (BialgHom.id k H) σ = MonoidHom.id _ :=
  MonoidHom.ext fun l ↦ Subtype.ext <| Multiplicative.toAdd.injective <| by simp

/-- The map induced by a composite of morphisms of coordinate rings is the composite of the induced
maps, in the opposite order. -/
@[simp]
theorem fixedCocharactersMap_comp (ψ : H' →ₐc[k] H'') (φ : H →ₐc[k] H') :
    fixedCocharactersMap (ψ.comp φ) σ =
      (fixedCocharactersMap φ σ).comp (fixedCocharactersMap ψ σ) :=
  MonoidHom.ext fun l ↦ Subtype.ext <| Multiplicative.toAdd.injective <| by simp

end Map

end Fixed

section Points

variable {k L H : Type*} [CommRing k] [CommRing L] [IsDomain L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  (hsplit : SplitsOver k L H) {σ : L ≃ₐ[k] L} {o : Lˣ →* Multiplicative ℤ}
  (ho : o.comp (Units.map (σ : L →* L)) = o)

/-- **The fixed cocharacter of a rational point.** For a `σ`-invariant homomorphism `o : Lˣ → ℤ`,
the cocharacter `χ ↦ o (χ(t))` of a point `t` of `T(k)` is fixed by `σ`. -/
noncomputable def fixedCocharacterOfPoint : WithConv (H →ₐ[k] k) →* fixedCocharacters H σ :=
  ((cocharacterOfPoint hsplit o).comp (AlgHom.mapValue (Algebra.ofId k L))).codRestrict _ fun t ↦ by
    have h := toAdd_cocharacterOfPoint_mapValue hsplit ho (AlgHom.mapValue (Algebra.ofId k L) t)
    rw [AlgHom.mapValue_mapValue_ofId] at h
    exact mem_fixedCocharacters_iff.mpr h.symm

@[simp]
theorem coe_fixedCocharacterOfPoint (t : WithConv (H →ₐ[k] k)) :
    (fixedCocharacterOfPoint hsplit ho t : Multiplicative (CocharacterGroup k L H)) =
      cocharacterOfPoint hsplit o (AlgHom.mapValue (Algebra.ofId k L) t) := by
  simp only [fixedCocharacterOfPoint, MonoidHom.codRestrict_apply, MonoidHom.comp_apply]

/-- The fixed cocharacter of a rational point `t` is trivial exactly when `o (χ(t)) = 0` for every
character `χ`. -/
theorem fixedCocharacterOfPoint_eq_one_iff {t : WithConv (H →ₐ[k] k)} :
    fixedCocharacterOfPoint hsplit ho t = 1 ↔ ∀ χ : CharacterGroup k L H,
      o (splitPointsMulEquiv L hsplit (AlgHom.mapValue (Algebra.ofId k L) t) χ) = 1 := by
  rw [← OneMemClass.coe_eq_one, coe_fixedCocharacterOfPoint, cocharacterOfPoint_apply,
    ← MonoidHom.mem_ker, MonoidHom.mem_ker_toIntDual, MonoidHom.range_le_ker_iff]
  simp [MonoidHom.ext_iff]

/-- **Naturality of the fixed cocharacter of a rational point** in the group. -/
theorem fixedCocharacterOfPoint_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')
    (t : WithConv (H' →ₐ[k] k)) :
    fixedCocharacterOfPoint hsplit ho (BialgHom.mapDomain φ t) =
      fixedCocharactersMap φ σ (fixedCocharacterOfPoint hsplit' ho t) := by
  refine Subtype.ext (Multiplicative.toAdd.injective ?_)
  rw [coe_fixedCocharacterOfPoint, ← BialgHom.mapDomain_mapValue_apply,
    toAdd_cocharacterOfPoint_mapDomain hsplit hsplit', toAdd_coe_fixedCocharactersMap,
    coe_fixedCocharacterOfPoint]

section RightInverse

variable [FaithfulSMul k L] (hσ : {x : L | σ x = x} = Set.range (algebraMap k L))

include hσ in
/-- For a cocharacter `λ` fixed by `σ` and a unit `u` of the fixed ring of `σ`, the point `λ(u)` is
rational. -/
theorem pointOfCocharacter_mem_range_mapValue (u : kˣ) (l : fixedCocharacters H σ) :
    pointOfCocharacter hsplit (Units.map (algebraMap k L : k →* L) u) l ∈
      Set.range (AlgHom.mapValue (H := H) (Algebra.ofId k L)) := by
  refine (AlgHom.mem_mrange_mapValue_iff_mapValue_eq (φ := Algebra.ofId k L)
    (τ := (σ : L →ₐ[k] L)) (FaithfulSMul.algebraMap_injective k L)
    (by simpa [Set.ext_iff, Algebra.ofId_apply] using hσ)).mpr ?_
  have hu : Units.map (σ : L →* L) (Units.map (algebraMap k L : k →* L) u) =
      Units.map (algebraMap k L : k →* L) u := Units.ext (σ.commutes u)
  rw [← ofAdd_toAdd l.val, mapValue_pointOfCocharacter, hu,
    mem_fixedCocharacters_iff.mp l.property]

/-- **The rational point `λ(u)`** for a cocharacter `λ` fixed by `σ` and a unit `u` of the fixed
ring `k` of `σ`. -/
noncomputable def pointOfFixedCocharacter (u : kˣ) :
    fixedCocharacters H σ →* WithConv (H →ₐ[k] k) :=
  ((pointOfCocharacter hsplit (Units.map (algebraMap k L : k →* L) u)).comp
    (fixedCocharacters H σ).subtype).codLift (AlgHom.mapValue (Algebra.ofId k L))
    (AlgHom.mapValue_injective (FaithfulSMul.algebraMap_injective k L))
    fun l ↦ by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact pointOfCocharacter_mem_range_mapValue hsplit hσ u l

/-- Over `L`, the rational point `λ(u)` is the point `λ(u)` of `T(L)`. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side.
theorem mapValue_pointOfFixedCocharacter (u : kˣ) (l : fixedCocharacters H σ) :
    AlgHom.mapValue (Algebra.ofId k L) (pointOfFixedCocharacter hsplit hσ u l) =
      pointOfCocharacter hsplit (Units.map (algebraMap k L : k →* L) u) l := by
  rw [pointOfFixedCocharacter, MonoidHom.comp_codLift_apply, MonoidHom.comp_apply,
    Subgroup.coe_subtype]

/-- **The section.** If `o u = 1`, the fixed cocharacter of the rational point `λ(u)` is `λ`. -/
@[simp]
theorem fixedCocharacterOfPoint_pointOfFixedCocharacter {u : kˣ}
    (hu : o (Units.map (algebraMap k L : k →* L) u) = .ofAdd 1) (l : fixedCocharacters H σ) :
    fixedCocharacterOfPoint hsplit ho (pointOfFixedCocharacter hsplit hσ u l) = l :=
  Subtype.ext <| by
    rw [coe_fixedCocharacterOfPoint, mapValue_pointOfFixedCocharacter,
      cocharacterOfPoint_pointOfCocharacter hsplit hu]

/-- **Naturality of the rational point `λ(u)`** in the group: the image of `λ(u)` under a morphism
of affine groups is `λ'(u)`, for the image `λ'` of `λ`. -/
theorem mapDomain_pointOfFixedCocharacter {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H') (u : kˣ)
    (l : fixedCocharacters H' σ) :
    BialgHom.mapDomain φ (pointOfFixedCocharacter hsplit' hσ u l) =
      pointOfFixedCocharacter hsplit hσ u (fixedCocharactersMap φ σ l) := by
  apply AlgHom.mapValue_injective (H := H) (φ := Algebra.ofId k L)
    (FaithfulSMul.algebraMap_injective k L)
  rw [← BialgHom.mapDomain_mapValue_apply, mapValue_pointOfFixedCocharacter,
    mapValue_pointOfFixedCocharacter]
  simpa only [ofAdd_toAdd, ← toAdd_coe_fixedCocharactersMap] using
    mapDomain_pointOfCocharacter hsplit hsplit' φ (Units.map (algebraMap k L : k →* L) u)
      l.val.toAdd

end RightInverse

end Points

end TauCeti.MultiplicativeType
