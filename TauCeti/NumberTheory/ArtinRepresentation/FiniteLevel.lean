/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
public import TauCeti.NumberTheory.ArtinRepresentation.Basic
public import TauCeti.RepresentationTheory.Continuous.Intertwining

import Mathlib.FieldTheory.Normal.Closure
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RepresentationTheory.CharacterTable.Kernel
import TauCeti.RepresentationTheory.Continuous.Hom

/-!
# The Artin field and finite-level factorization

Every Artin representation `ρ : TauCeti.ArtinRep F V` has an open normal kernel `ρ.ker` in the
absolute Galois group `Field.absoluteGaloisGroup F = Gal(AlgebraicClosure F / F)`. Cutting out the
fixed field of `ρ.ker` inside the separable closure defines the **Artin field**
`TauCeti.ArtinRep.artinField ρ : IntermediateField F (AlgebraicClosure F)`:

```text
ρ.artinField = IntermediateField.fixedField ρ.ker ⊓ separableClosure F (AlgebraicClosure F)
```

Over an imperfect field `F` in positive characteristic, the full fixed field in `AlgebraicClosure F`
can contain purely inseparable elements and need not be finite or separable over `F`; intersecting
with `separableClosure F (AlgebraicClosure F)` produces a finite Galois extension of `F` whose
fixing subgroup is `ρ.ker`, and whose degree equals the order `Nat.card ρ.range` of the image of
`ρ`.

Inflation from any finite normal subextension `L : IntermediateField F (AlgebraicClosure F)` along
the restriction map `AlgEquiv.restrictNormalHom L` turns a representation `W` of `Gal(L / F)` on `V`
into an Artin representation `TauCeti.ArtinRep.ofFinite L W`. Conversely, `ρ` descends through the
quotient isomorphism `Field.absoluteGaloisGroup F ⧸ ρ.ker ≃ₜ* Gal(ρ.artinField / F)` to a
faithful finite-level representation `TauCeti.ArtinRep.toFinite ρ` on `Gal(ρ.artinField / F)`.
Inflation is injective on representations and on isomorphism classes, and `ρ` inflates from `L`
precisely when `ρ.artinField ≤ L`.

Finally, since every element of the finite quotient `Gal(ρ.artinField / F)` has finite order, the
kernel of `ρ` is detected by its character: `g ∈ ρ.ker ↔ ρ.character g = ρ.character 1`.
Thus the Artin field is also the separable part of the fixed field of the locus where
`ρ.character` takes the value `ρ.character 1`.

## Main definitions

* `TauCeti.ArtinRep.artinField`: the finite Galois intermediate field of `AlgebraicClosure F` cut
  out by `ρ.ker`.
* `TauCeti.ArtinRep.ofFinite`: inflation of a representation of `Gal(L / F)` along
  `AlgEquiv.restrictNormalHom L` to an Artin representation of `F`.
* `TauCeti.ArtinRep.toFinite`: the faithful representation of `Gal(ρ.artinField / F)` attached to
  `ρ`.

## Main results

* `TauCeti.ArtinRep.finite_galois_artinField`: `ρ.artinField` is finite Galois over `F` of degree
  `Nat.card ρ.range`.
* `TauCeti.ArtinRep.fixingSubgroup_artinField`: `ρ.artinField.fixingSubgroup = ρ.ker`.
* `TauCeti.ArtinRep.ofFinite_injective`, `TauCeti.ArtinRep.nonempty_equiv_ofFinite_iff`:
  inflation from a finite normal subextension is injective on representations and on equivalence
  classes.
* `TauCeti.ArtinRep.ofFinite_artinField_toFinite`, `TauCeti.ArtinRep.toFinite_injective`:
  `ρ.toFinite` is faithful and inflates back to `ρ`.
* `TauCeti.ArtinRep.exists_ofFinite_eq_iff`, `TauCeti.ArtinRep.exists_finite_galois_factorization`:
  an Artin representation inflates from a finite normal subextension `L` if and only if
  `ρ.artinField ≤ L`, and always factors through a finite Galois extension.
* `TauCeti.ArtinRep.mem_ker_iff_character_eq`,
  `TauCeti.ArtinRep.artinField_eq_fixedField_character`:
  the kernel and the Artin field are determined by the character.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
* J.-P. Serre, *Linear Representations of Finite Groups*, §2.1.
* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, §2.1, p. 53.
-/

public section

noncomputable section

namespace TauCeti

namespace ArtinRep

variable {F : Type*} [Field F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

/-! ### The Artin field -/

/-- **The Artin field** of an Artin representation `ρ`: the separable part of the fixed field of
`ρ.ker` in `AlgebraicClosure F`. It is a finite Galois extension of `F` of degree
`Nat.card ρ.range` (`TauCeti.ArtinRep.finite_galois_artinField`) whose fixing subgroup is `ρ.ker`
(`TauCeti.ArtinRep.fixingSubgroup_artinField`). -/
def artinField (ρ : ArtinRep F V) : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.fixedField ρ.ker ⊓ separableClosure F (AlgebraicClosure F)

/-- An element of `AlgebraicClosure F` lies in `ρ.artinField` iff it is separable over `F` and
fixed by every element of `ρ.ker`. -/
@[simp]
theorem mem_artinField {ρ : ArtinRep F V} {x : AlgebraicClosure F} :
    x ∈ ρ.artinField ↔
      (∀ g ∈ ρ.ker, DFunLike.coe (F := Gal(AlgebraicClosure F / F)) g x = x) ∧
        IsSeparable F x := by
  simp only [artinField, IntermediateField.mem_inf, mem_separableClosure_iff]
  have hfix : x ∈ IntermediateField.fixedField (ρ.ker : Subgroup Gal(AlgebraicClosure F / F)) ↔
      ∀ g ∈ ρ.ker, DFunLike.coe (F := Gal(AlgebraicClosure F / F)) g x = x := by
    let H : Subgroup Gal(AlgebraicClosure F / F) := ρ.ker
    -- `Field.absoluteGaloisGroup F` carries its own derived group instance, so expose `H` as a
    -- subgroup of `Gal(AlgebraicClosure F / F)` for `mem_fixedField_iff` to match.
    change x ∈ IntermediateField.fixedField H ↔ _
    rw [IntermediateField.mem_fixedField_iff]
    rfl
  exact and_congr_left fun _ ↦ hfix

/-- The Artin field lies inside the separable closure. -/
theorem artinField_le_separableClosure (ρ : ArtinRep F V) :
    ρ.artinField ≤ separableClosure F (AlgebraicClosure F) :=
  inf_le_right

/-- The Artin field lies inside the fixed field of the kernel. -/
theorem artinField_le_fixedField (ρ : ArtinRep F V) :
    ρ.artinField ≤ IntermediateField.fixedField ρ.ker :=
  inf_le_left

/-- The Artin field of an Artin representation is finite-dimensional over `F`. -/
instance finiteDimensional_artinField (ρ : ArtinRep F V) : FiniteDimensional F ρ.artinField :=
  IntermediateField.finiteDimensional_fixedField_inf_separableClosure_of_isOpen ρ.isOpen_ker

/-- The Artin field of an Artin representation is separable over `F`. -/
instance isSeparable_artinField (ρ : ArtinRep F V) : Algebra.IsSeparable F ρ.artinField :=
  (_root_.le_separableClosure_iff F (AlgebraicClosure F) ρ.artinField).mp inf_le_right

/-- The Artin field of an Artin representation is normal over `F`. -/
instance normal_artinField (ρ : ArtinRep F V) : Normal F ρ.artinField := by
  refine IntermediateField.normal_iff_forall_map_le'.mpr ?_
  rintro σ _ ⟨x, hx, rfl⟩
  have hx' : x ∈ ρ.artinField := hx
  rw [mem_artinField] at hx' ⊢
  refine ⟨fun g hg ↦ ?_, (AlgEquiv.isSeparable_iff σ).mpr hx'.2⟩
  let σ' : Field.absoluteGaloisGroup F := σ
  have hconj : σ'⁻¹ * g * σ' ∈ ρ.ker := ρ.normal_ker.conj_mem' g hg σ'
  exact (AlgEquiv.symm_apply_eq σ).mp (hx'.1 _ hconj)

/-- The Artin field of an Artin representation is Galois over `F`. -/
instance isGalois_artinField (ρ : ArtinRep F V) : IsGalois F ρ.artinField where

/-- **The subgroup fixing the Artin field is the kernel of the representation.** -/
@[simp]
theorem fixingSubgroup_artinField (ρ : ArtinRep F V) : ρ.artinField.fixingSubgroup = ρ.ker := by
  rw [artinField, IntermediateField.fixingSubgroup_inf_separableClosure,
    TauCeti.fixingSubgroup_fixedField ρ.isClosed_ker]

/-- **The degree of the Artin field is the size of the image of `ρ`.** -/
theorem finrank_artinField (ρ : ArtinRep F V) :
    Module.finrank F ρ.artinField = Nat.card ρ.range := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index_of_le_separableClosure
    ρ.artinField ρ.artinField_le_separableClosure, fixingSubgroup_artinField, ρ.natCard_range]
  -- `Subgroup.index` on `Gal(AlgebraicClosure F / F)` and `Field.absoluteGaloisGroup F` agree
  -- definitionally.
  rfl

/-- **The Artin field is a finite Galois extension of `F` whose degree equals the order of the
image of `ρ`.** -/
theorem finite_galois_artinField (ρ : ArtinRep F V) :
    FiniteDimensional F ρ.artinField ∧ IsGalois F ρ.artinField ∧
      Module.finrank F ρ.artinField = Nat.card ρ.range :=
  ⟨inferInstance, inferInstance, ρ.finrank_artinField⟩

/-- The Artin field is contained in an intermediate field `L` of `AlgebraicClosure F` if and only
if every automorphism fixing `L` lies in `ρ.ker`. -/
theorem artinField_le_iff {ρ : ArtinRep F V} {L : IntermediateField F (AlgebraicClosure F)} :
    ρ.artinField ≤ L ↔
      (L.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup F)) ≤ ρ.ker := by
  have hfix : (ρ.artinField.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup F)) = ρ.ker :=
    ρ.fixingSubgroup_artinField
  rw [← hfix]
  exact (IntermediateField.fixingSubgroup_le_iff_of_le_separableClosure
    ρ.artinField_le_separableClosure).symm

/-- The Artin field is trivial if and only if the representation is trivial. -/
@[simp]
theorem artinField_eq_bot_iff {ρ : ArtinRep F V} : ρ.artinField = ⊥ ↔ ρ.ker = ⊤ := by
  rw [← le_bot_iff, artinField_le_iff]
  have hbot : ((⊥ : IntermediateField F (AlgebraicClosure F)).fixingSubgroup :
      Subgroup (Field.absoluteGaloisGroup F)) = (⊤ : Subgroup (Field.absoluteGaloisGroup F)) :=
    IntermediateField.fixingSubgroup_bot
  exact ⟨fun h ↦ eq_top_iff.mpr (hbot ▸ h), fun h ↦ hbot ▸ le_of_eq h.symm⟩

/-- The Artin field of the trivial representation is `F`. -/
@[simp]
theorem artinField_trivial : (trivial F V).artinField = ⊥ :=
  artinField_eq_bot_iff.mpr ker_trivial

/-- On a zero space the Artin field is `F`. -/
theorem artinField_eq_bot_of_subsingleton [Subsingleton V] (ρ : ArtinRep F V) :
    ρ.artinField = ⊥ :=
  artinField_eq_bot_iff.mpr ρ.ker_eq_top_of_subsingleton

/-! ### Inflation from a finite normal extension -/

section OfFinite

variable (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [Normal F L]

/-- **Inflation from a finite normal subextension**: a representation `W` of `Gal(L / F)` on `V`
pulls back along `AlgEquiv.restrictNormalHom L` to an Artin representation of `F`, continuous
because its kernel contains the open subgroup `L.fixingSubgroup`. -/
def ofFinite (W : Representation ℂ (L ≃ₐ[F] L) V) : ArtinRep F V where
  toContRepresentation := Representation.toContRepresentation
    { toFun g := W (AlgEquiv.restrictNormalHom L g)
      map_one' := by
        have h1 : AlgEquiv.restrictNormalHom L (1 : Gal(AlgebraicClosure F / F)) = 1 := map_one _
        -- Expose `1` in `Gal(AlgebraicClosure F / F)` so `h1` matches.
        change W (AlgEquiv.restrictNormalHom L (1 : Gal(AlgebraicClosure F / F))) = 1
        rw [h1, map_one]
      map_mul' g h := by
        have hmul : AlgEquiv.restrictNormalHom L ((g : Gal(AlgebraicClosure F / F)) * h) =
            AlgEquiv.restrictNormalHom L g * AlgEquiv.restrictNormalHom L h := map_mul _ _ _
        -- Expose `*` in `Gal(AlgebraicClosure F / F)` so `hmul` matches.
        change W (AlgEquiv.restrictNormalHom L ((g : Gal(AlgebraicClosure F / F)) * h)) =
          W (AlgEquiv.restrictNormalHom L g) * W (AlgEquiv.restrictNormalHom L h)
        rw [hmul, map_mul] }
  continuous_toFun := by
    refine (ContRepresentation.continuous_iff_isOpen_ker _).mpr ?_
    let K : Subgroup (Field.absoluteGaloisGroup F) := L.fixingSubgroup
    have hK : IsOpen (K : Set (Field.absoluteGaloisGroup F)) := L.fixingSubgroup_isOpen
    refine Subgroup.isOpen_mono (H₁ := K) (fun g hg ↦ ?_) hK
    let g₀ : Gal(AlgebraicClosure F / F) := g
    have hg' : g₀ ∈ L.fixingSubgroup := hg
    rw [← L.restrictNormalHom_ker, MonoidHom.mem_ker] at hg'
    rw [MonoidHom.mem_ker]
    exact ContinuousLinearMap.ext fun v ↦ by
      rw [ContRepresentation.toMonoidHom_apply, Representation.toContRepresentation_apply]
      -- Unfold `MonoidHom.coe_mk` to expose `W (AlgEquiv.restrictNormalHom L g₀) v = v`.
      change W (AlgEquiv.restrictNormalHom L g₀) v = v
      rw [hg', map_one]
      rfl

/-- Evaluation of an inflated Artin representation on a vector. -/
@[simp]
theorem ofFinite_apply (W : Representation ℂ (L ≃ₐ[F] L) V) (g : Field.absoluteGaloisGroup F)
    (v : V) : ofFinite L W g v = W (AlgEquiv.restrictNormalHom L g) v :=
  Representation.toContRepresentation_apply _ g v

/-- Evaluating the underlying linear representation of `ofFinite L W` at `g` gives `W` at the
restriction of `g` to `L`. -/
@[simp]
theorem toRepresentation_ofFinite_apply (W : Representation ℂ (L ≃ₐ[F] L) V)
    (g : Field.absoluteGaloisGroup F) :
    (ofFinite L W).toRepresentation g = W (AlgEquiv.restrictNormalHom L g) :=
  LinearMap.ext (ofFinite_apply L W g)

/-- An automorphism `g` lies in the kernel of `ofFinite L W` if and only if its restriction to
`L` lies in `W.ker`. -/
theorem mem_ker_ofFinite (W : Representation ℂ (L ≃ₐ[F] L) V)
    {g : Field.absoluteGaloisGroup F} :
    g ∈ (ofFinite L W).ker ↔ AlgEquiv.restrictNormalHom L g ∈ W.ker := by
  rw [← ker_toRepresentation, MonoidHom.mem_ker, MonoidHom.mem_ker,
    toRepresentation_ofFinite_apply]

/-- Every automorphism fixing `L` lies in the kernel of `ofFinite L W`. -/
theorem fixingSubgroup_le_ker_ofFinite (W : Representation ℂ (L ≃ₐ[F] L) V) :
    (L.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup F)) ≤ (ofFinite L W).ker := by
  intro (g : Field.absoluteGaloisGroup F) hg
  let g₀ : Gal(AlgebraicClosure F / F) := g
  have hg' : g₀ ∈ L.fixingSubgroup := hg
  rw [← L.restrictNormalHom_ker, MonoidHom.mem_ker] at hg'
  exact (mem_ker (ρ := ofFinite L W) (g := g)).mpr <| ContinuousLinearMap.ext fun v ↦ by
    have hg'' : AlgEquiv.restrictNormalHom L (g : Gal(AlgebraicClosure F / F)) = 1 := hg'
    rw [ofFinite_apply]
    simp [hg'']

/-- The Artin field of an Artin representation inflated from `L` is contained in `L`. -/
theorem artinField_ofFinite_le (W : Representation ℂ (L ≃ₐ[F] L) V) :
    (ofFinite L W).artinField ≤ L :=
  artinField_le_iff.mpr (fixingSubgroup_le_ker_ofFinite L W)

/-- The value of the character of `ofFinite L W` at `g` is `W.character` at the restriction of `g`
to `L`. -/
theorem character_ofFinite_apply (W : Representation ℂ (L ≃ₐ[F] L) V)
    (g : Field.absoluteGaloisGroup F) :
    (ofFinite L W).character g = W.character (AlgEquiv.restrictNormalHom L g) := by
  rw [character_apply, Representation.character]
  exact congr_arg (LinearMap.trace ℂ V) (LinearMap.ext (ofFinite_apply L W g))

/-- The character of `ofFinite L W`, as a continuous function on `Field.absoluteGaloisGroup F`, is
`W.character` precomposed with restriction to `L`. -/
@[simp]
theorem character_ofFinite (W : Representation ℂ (L ≃ₐ[F] L) V) :
    (ofFinite L W).character =
      (⟨W.character, continuous_of_discreteTopology⟩ : C(L ≃ₐ[F] L, ℂ)).comp
        ⟨AlgEquiv.restrictNormalHom L, InfiniteGalois.restrictNormalHom_continuous L⟩ :=
  ContinuousMap.ext (character_ofFinite_apply L W)

/-- Inflation from a finite normal subextension `L` is injective on representations. -/
theorem ofFinite_injective : Function.Injective (ofFinite (F := F) (V := V) L) := by
  intro W₁ W₂ h
  ext σ v
  obtain ⟨g, hgσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) σ
  let g' : Field.absoluteGaloisGroup F := g
  have hg := ContinuousLinearMap.ext_iff.mp (DFunLike.congr_fun h g') v
  rw [ofFinite_apply, ofFinite_apply] at hg
  rw [← hgσ]
  exact hg

/-- Inflating the trivial representation of `Gal(L / F)` gives the trivial Artin representation. -/
@[simp]
theorem ofFinite_trivial :
    ofFinite L (Representation.trivial ℂ (L ≃ₐ[F] L) V) = trivial F V := by
  refine ArtinRep.ext fun g ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp

/-- Equivariant linear equivalences between `ofFinite L W₁` and `ofFinite L W₂` correspond
bijectively to equivariant linear equivalences between `W₁` and `W₂`. -/
def equivOfFiniteEquiv {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [FiniteDimensional ℂ V'] (W₁ : Representation ℂ (L ≃ₐ[F] L) V)
    (W₂ : Representation ℂ (L ≃ₐ[F] L) V') :
    Representation.Equiv (ofFinite L W₁).toRepresentation (ofFinite L W₂).toRepresentation ≃
      Representation.Equiv W₁ W₂ where
  toFun e := .mk e.toLinearEquiv fun σ ↦ by
    obtain ⟨g, hgσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) σ
    let g' : Field.absoluteGaloisGroup F := g
    refine LinearMap.ext fun v ↦ ?_
    have h := LinearMap.congr_fun (e.isIntertwining' g') v
    simpa only [← hgσ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      toRepresentation_ofFinite_apply] using h
  invFun e := .mk e.toLinearEquiv fun g ↦
    LinearMap.ext fun v ↦ by
      have h := LinearMap.congr_fun (e.isIntertwining' (AlgEquiv.restrictNormalHom L g)) v
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        toRepresentation_ofFinite_apply] using h
  left_inv _ := Representation.Equiv.ext rfl
  right_inv _ := Representation.Equiv.ext rfl

/-- **Inflation is injective on isomorphism classes**: two inflated representations are isomorphic
if and only if the underlying finite-level representations are isomorphic. -/
theorem nonempty_equiv_ofFinite_iff {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [FiniteDimensional ℂ V'] (W₁ : Representation ℂ (L ≃ₐ[F] L) V)
    (W₂ : Representation ℂ (L ≃ₐ[F] L) V') :
    Nonempty (Representation.Equiv (ofFinite L W₁).toRepresentation
        (ofFinite L W₂).toRepresentation) ↔ Nonempty (Representation.Equiv W₁ W₂) :=
  (equivOfFiniteEquiv L W₁ W₂).nonempty_congr

/-- **Inflation is injective on continuous isomorphism classes**. -/
theorem nonempty_contEquiv_ofFinite_iff {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [FiniteDimensional ℂ V'] (W₁ : Representation ℂ (L ≃ₐ[F] L) V)
    (W₂ : Representation ℂ (L ≃ₐ[F] L) V') :
    Nonempty (_root_.ContRepresentation.Equiv (ofFinite L W₁).toContRepresentation
        (ofFinite L W₂).toContRepresentation) ↔ Nonempty (Representation.Equiv W₁ W₂) :=
  ContRepresentation.nonempty_equiv_iff.trans (nonempty_equiv_ofFinite_iff L W₁ W₂)

/-- Inflating a representation of `Gal(L₁ / F)` along `L₁ ≤ L₂` to `Gal(L₂ / F)` and then
to `F` agrees with inflating directly from `L₁`. -/
theorem ofFinite_comp_restrictNormalHom {L₁ L₂ : IntermediateField F (AlgebraicClosure F)}
    [FiniteDimensional F L₁] [Normal F L₁] [FiniteDimensional F L₂] [Normal F L₂]
    (h : L₁ ≤ L₂) (W : Representation ℂ (L₁ ≃ₐ[F] L₁) V) :
    ofFinite L₂ (MonoidHom.comp W (IntermediateField.inclusion h).restrictNormalHom :
        Representation ℂ (L₂ ≃ₐ[F] L₂) V) = ofFinite L₁ W := by
  refine ArtinRep.ext fun g ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp [IntermediateField.restrictNormalHom_inclusion h g]

end OfFinite

/-! ### The faithful finite-level representation and factorization -/

private instance isTrivial_comp_ker_subtype (ρ : ArtinRep F V) :
    Representation.IsTrivial (MonoidHom.comp ρ.toRepresentation ρ.ker.subtype) :=
  ⟨fun ⟨g, hg⟩ ↦ LinearMap.ext fun v ↦ by simp [MonoidHom.comp_apply, mem_ker.mp hg]⟩

/-- **The faithful finite-level representation** attached to an Artin representation `ρ`:
descending `ρ.toRepresentation` to `Field.absoluteGaloisGroup F ⧸ ρ.ker` and transporting along
`TauCeti.absoluteGaloisGroupQuotientEquivOfEq` gives a faithful representation of
`Gal(ρ.artinField / F)` on `V` (`TauCeti.ArtinRep.toFinite_injective`) whose inflation is `ρ`
(`TauCeti.ArtinRep.ofFinite_artinField_toFinite`). -/
def toFinite (ρ : ArtinRep F V) : Representation ℂ (ρ.artinField ≃ₐ[F] ρ.artinField) V :=
  MonoidHom.comp (ρ.toRepresentation.ofQuotient ρ.ker)
    (TauCeti.absoluteGaloisGroupQuotientEquivOfEq
      -- Read the equality in `Subgroup (Field.absoluteGaloisGroup F)` as required by the quotient
      -- comparison isomorphism.
      (show ρ.ker = ρ.artinField.fixingSubgroup from ρ.fixingSubgroup_artinField.symm)
      ).symm.toMulEquiv.toMonoidHom

/-- Evaluating `ρ.toFinite` on the restriction of `g : Field.absoluteGaloisGroup F` recovers
`ρ g`. -/
@[simp]
theorem toFinite_restrictNormalHom (ρ : ArtinRep F V) (g : Field.absoluteGaloisGroup F) :
    ρ.toFinite (AlgEquiv.restrictNormalHom ρ.artinField g) = ρ.toRepresentation g := by
  ext v
  dsimp [toFinite]
  have hsymm := absoluteGaloisGroupQuotientEquivOfEq_symm_restrictNormalHom
    -- Match the subgroup equality argument used in `toFinite`.
    (show ρ.ker = ρ.artinField.fixingSubgroup from ρ.fixingSubgroup_artinField.symm) g
  exact (congr_fun (congr_arg DFunLike.coe
    (congr_arg (ρ.toRepresentation.ofQuotient ρ.ker) hsymm)) v).trans
    (Representation.ofQuotient_coe_apply ρ.toRepresentation ρ.ker g v)

/-- Pointwise evaluation of `ρ.toFinite` on the restriction of `g` recovers `ρ g v`. -/
theorem toFinite_restrictNormalHom_apply (ρ : ArtinRep F V) (g : Field.absoluteGaloisGroup F)
    (v : V) :
    ρ.toFinite (AlgEquiv.restrictNormalHom ρ.artinField g) v = ρ g v := by
  rw [toFinite_restrictNormalHom, toRepresentation_apply]

/-- **Inflating `ρ.toFinite` from `ρ.artinField` recovers `ρ`.** -/
@[simp]
theorem ofFinite_artinField_toFinite (ρ : ArtinRep F V) :
    ofFinite ρ.artinField ρ.toFinite = ρ := by
  refine ArtinRep.ext fun g ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [ofFinite_apply, ρ.toFinite_restrictNormalHom_apply g v]

/-- The kernel of `ρ.toFinite` on `Gal(ρ.artinField / F)` is trivial. -/
@[simp]
theorem ker_toFinite (ρ : ArtinRep F V) : ρ.toFinite.ker = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) σ
  have hrep : ρ.toRepresentation (g : Field.absoluteGaloisGroup F) = 1 :=
    (ρ.toFinite_restrictNormalHom g).symm.trans hσ
  have hg : (g : Field.absoluteGaloisGroup F) ∈ ρ.ker := by
    rw [← ker_toRepresentation]
    exact hrep
  have hg' : g ∈ ρ.artinField.fixingSubgroup := by
    have hfix : (ρ.artinField.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup F)) = ρ.ker :=
      ρ.fixingSubgroup_artinField
    exact hfix ▸ hg
  rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker] at hg'
  exact hg'

/-- **`ρ.toFinite` is a faithful representation of `Gal(ρ.artinField / F)`.** -/
theorem toFinite_injective (ρ : ArtinRep F V) : Function.Injective ρ.toFinite :=
  (MonoidHom.ker_eq_bot_iff ρ.toFinite).mp ρ.ker_toFinite

/-- The character of `ρ.toFinite` evaluated at the restriction of `g` is `ρ.character g`. -/
@[simp]
theorem character_toFinite_restrictNormalHom (ρ : ArtinRep F V) (g : Field.absoluteGaloisGroup F) :
    ρ.toFinite.character (AlgEquiv.restrictNormalHom ρ.artinField g) = ρ.character g := by
  rw [← character_ofFinite_apply ρ.artinField ρ.toFinite g, ofFinite_artinField_toFinite]

/-- **Criterion for factoring through a finite normal subextension**: an Artin representation `ρ`
is inflated from `L` if and only if `ρ.artinField ≤ L`. -/
theorem exists_ofFinite_eq_iff (ρ : ArtinRep F V)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [Normal F L] :
    (∃ W, ofFinite L W = ρ) ↔ ρ.artinField ≤ L := by
  refine ⟨?_, fun h ↦
    ⟨MonoidHom.comp ρ.toFinite (IntermediateField.inclusion h).restrictNormalHom, ?_⟩⟩
  · rintro ⟨W, rfl⟩
    exact artinField_ofFinite_le L W
  · rw [ofFinite_comp_restrictNormalHom h, ofFinite_artinField_toFinite]

/-- **Unique factorization through a finite normal subextension**: there is a unique representation
of `Gal(L / F)` inflating to `ρ` if and only if `ρ.artinField ≤ L`. -/
theorem existsUnique_ofFinite_eq_iff (ρ : ArtinRep F V)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [Normal F L] :
    (∃! W, ofFinite L W = ρ) ↔ ρ.artinField ≤ L := by
  refine ⟨fun ⟨W, hW, _⟩ ↦ (exists_ofFinite_eq_iff ρ L).mp ⟨W, hW⟩, fun h ↦ ?_⟩
  obtain ⟨W, hW⟩ := (exists_ofFinite_eq_iff ρ L).mpr h
  exact ⟨W, hW, fun W' hW' ↦ ofFinite_injective L (hW'.trans hW.symm)⟩

/-- **Every Artin representation factors through a finite Galois extension of `F`**, via the
restriction map from `Field.absoluteGaloisGroup F`. -/
theorem exists_finite_galois_factorization (ρ : ArtinRep F V) :
    ∃ (L : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F L)
      (_ : IsGalois F L) (τ : Representation ℂ (L ≃ₐ[F] L) V),
      ∀ g : Field.absoluteGaloisGroup F,
        ρ.toRepresentation g = τ (AlgEquiv.restrictNormalHom L g) :=
  ⟨ρ.artinField, inferInstance, inferInstance, ρ.toFinite,
    fun g ↦ (ρ.toFinite_restrictNormalHom g).symm⟩

/-! ### Character kernel and the Artin field -/

/-- **The kernel of an Artin representation is cut out by its character**: `g ∈ ρ.ker` iff
`ρ.character g = ρ.character 1`. -/
theorem mem_ker_iff_character_eq {ρ : ArtinRep F V} {g : Field.absoluteGaloisGroup F} :
    g ∈ ρ.ker ↔ ρ.character g = ρ.character 1 := by
  have hfin : IsOfFinOrder (AlgEquiv.restrictNormalHom ρ.artinField g) := isOfFinOrder_of_finite _
  have hker : g ∈ ρ.ker ↔ AlgEquiv.restrictNormalHom ρ.artinField g ∈ ρ.toFinite.ker := by
    rw [← ker_toRepresentation, MonoidHom.mem_ker, ← ρ.toFinite_restrictNormalHom g,
      MonoidHom.mem_ker]
  have hone : ρ.toFinite.character 1 = ρ.character 1 := by
    rw [← map_one (AlgEquiv.restrictNormalHom (K₁ := AlgebraicClosure F) ρ.artinField)]
    exact character_toFinite_restrictNormalHom ρ 1
  rw [hker, ρ.toFinite.mem_ker_iff_char_eq hfin, hone, character_toFinite_restrictNormalHom]

/-- The character of an Artin representation attains the dimension `Module.finrank ℂ V` at `g` if
and only if `g ∈ ρ.ker`. -/
theorem character_eq_finrank_iff {ρ : ArtinRep F V} {g : Field.absoluteGaloisGroup F} :
    ρ.character g = (Module.finrank ℂ V : ℂ) ↔ g ∈ ρ.ker := by
  rw [← ρ.toContRepresentation.character_one ρ.continuous, mem_ker_iff_character_eq]

/-- The kernel of an Artin representation as the set of elements where the character equals its
value at `1`. -/
theorem coe_ker_eq_setOf_character_eq (ρ : ArtinRep F V) :
    (ρ.ker : Set (Field.absoluteGaloisGroup F)) = {g | ρ.character g = ρ.character 1} :=
  Set.ext fun _ ↦ ρ.mem_ker_iff_character_eq

/-- Two Artin representations with the same character have the same kernel. -/
theorem ker_eq_ker_of_character_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : ArtinRep F V} {σ : ArtinRep F W}
    (h : ρ.character = σ.character) : ρ.ker = σ.ker := by
  ext g
  rw [mem_ker_iff_character_eq, mem_ker_iff_character_eq, h]

/-- Two Artin representations with the same character cut out the same Artin field. -/
theorem artinField_eq_of_character_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : ArtinRep F V} {σ : ArtinRep F W}
    (h : ρ.character = σ.character) : ρ.artinField = σ.artinField := by
  simp only [artinField, ker_eq_ker_of_character_eq h]

/-- An element of `AlgebraicClosure F` lies in `ρ.artinField` if and only if it is separable over
`F` and fixed by every automorphism at which `ρ.character` takes its value at `1`. -/
theorem mem_artinField_iff_character {ρ : ArtinRep F V} {x : AlgebraicClosure F} :
    x ∈ ρ.artinField ↔
      (∀ g : Field.absoluteGaloisGroup F,
        ρ.character g = ρ.character 1 →
          DFunLike.coe (F := Gal(AlgebraicClosure F / F)) g x = x) ∧
        IsSeparable F x := by
  simp_rw [mem_artinField, mem_ker_iff_character_eq]

/-- **The Artin field is cut out by the character**: `ρ.artinField` is the separable part of the
fixed field of `{g | ρ.character g = ρ.character 1}`. -/
theorem artinField_eq_fixedField_character (ρ : ArtinRep F V) :
    ρ.artinField =
      IntermediateField.fixedField
          (Subgroup.closure
            {g : Field.absoluteGaloisGroup F | ρ.character g = ρ.character 1}) ⊓
        separableClosure F (AlgebraicClosure F) := by
  have hcl :
      (Subgroup.closure {g : Field.absoluteGaloisGroup F | ρ.character g = ρ.character 1} :
          Subgroup (Field.absoluteGaloisGroup F)) =
        ρ.ker := by
    rw [← coe_ker_eq_setOf_character_eq, Subgroup.closure_eq]
  exact congr_arg
    (fun H : Subgroup (Field.absoluteGaloisGroup F) ↦
      IntermediateField.fixedField H ⊓ separableClosure F (AlgebraicClosure F))
    hcl.symm

end ArtinRep

end TauCeti
