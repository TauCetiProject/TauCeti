/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArtinRepresentation.Restriction
public import TauCeti.NumberTheory.ArtinRepresentation.Semisimple
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.FrobeniusReciprocity
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Character

/-!
# Induction of Artin representations from a finite extension

Let `L/F` be a finite extension and `σ : L →ₐ[F] Fˢ` an `F`-embedding of `L` into the separable
closure of `F`, so that `G_L` is identified with the open subgroup
`H = (absoluteGaloisGroupExtend F L σ).range` of `G_F`, of index `[L : F]`. An Artin
representation `τ` of `L` on `W` induces an Artin representation `τ.ind σ` of `F`: its space
`TauCeti.ArtinRep.indV σ τ` consists of the continuous functions `f : G_F → W` with
`f (g * x) = τ g (f x)` for `g ∈ G_L` (read in `G_F` through the embedding), and `y ∈ G_F` acts by
right translation, `(y • f) x = f (x * y)`. It is the continuous induction
`TauCeti.ContinuousRep.ind` from the open subgroup `H`, so its space carries the supremum norm of
continuous functions on the compact group `G_F`.

The induced representation has dimension `[L : F] · dim τ` (`TauCeti.ArtinRep.finrank_indV`). For
`W ≠ 0` its kernel is the normal core in `G_F` of the image of the kernel of `τ`
(`TauCeti.ArtinRep.ker_ind`), the largest normal subgroup of `G_F` contained in it; for `W = 0` the
kernel is all of `G_F`. Induction satisfies **Frobenius reciprocity** with restriction
`TauCeti.ArtinRep.restrict`: the intertwiners from `τ.ind σ` to an Artin representation `ρ` of `F`
correspond linearly to the intertwiners from `τ` to `ρ.restrict σ`
(`TauCeti.ArtinRep.indIntertwiningMapEquiv`), so the two spaces have the same dimension
(`TauCeti.ArtinRep.finrank_intertwiningMap_ind`). Read through the descents to finite Galois
groups, this is the identity of character pairings `⟨χ_{ind τ}, χ_ρ⟩ = ⟨χ_τ, χ_{ρ|_L}⟩`
(`TauCeti.ArtinRep.characterPairing_ind`).

The character of `τ.ind σ` is the **induced class function** of the character of `τ`
(`TauCeti.ArtinRep.character_ind`): its value at `y ∈ G_F` is the sum of `χ_τ (t⁻¹ y t)` over the
left coset representatives `t` of the image of `G_L` with `t⁻¹ y t` in that image, read in `G_L`.
In particular it vanishes at every `y` no conjugate of which lies in the image of `G_L`
(`TauCeti.ArtinRep.character_ind_apply_eq_zero`). The images of `G_L` along two embeddings are
conjugate in `G_F`, so the character, and with it the equivalence class of `τ.ind σ`, does not
depend on `σ` (`TauCeti.ArtinRep.nonempty_equiv_ind`).

## Main definitions

* `TauCeti.ArtinRep.toRangeRep`: an Artin representation of `L` read as a jointly continuous
  representation of the image of `G_L` in `G_F`.
* `TauCeti.ArtinRep.indV`: the space of the induced representation.
* `TauCeti.ArtinRep.ind`: the induction of an Artin representation of `L` to `F`.
* `TauCeti.ArtinRep.indIntertwiningMapEquiv`: Frobenius reciprocity.

## Main results

* `TauCeti.ArtinRep.mem_indV_iff`: membership in the induced space.
* `TauCeti.ArtinRep.ind_apply_apply`: `G_F` acts on the induced space by right translation.
* `TauCeti.ArtinRep.finrank_indV`: the dimension of an induced representation.
* `TauCeti.ArtinRep.ker_ind`: the kernel of an induced representation.
* `TauCeti.ArtinRep.character_ind`: the character of an induced representation is the induced
  class function of the character.
* `TauCeti.ArtinRep.character_ind_eq_character_ind`, `TauCeti.ArtinRep.nonempty_equiv_ind`: the
  character and the equivalence class of an induced representation do not depend on the embedding.
* `TauCeti.ArtinRep.finrank_intertwiningMap_ind`: Frobenius reciprocity for dimensions of
  intertwiners.
* `TauCeti.ArtinRep.characterPairing_ind`: Frobenius reciprocity for character pairings.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §§7.1–7.2 (induced representations, their
  characters, and Frobenius reciprocity).
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
-/

public section

noncomputable section

namespace TauCeti

namespace ArtinRep

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L]
  (σ : L →ₐ[F] SeparableClosure F)
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-! ### The induced space -/

/-- An Artin representation `τ` of `L`, read as a jointly continuous representation of the image
`(absoluteGaloisGroupExtend F L σ).range` of `G_L` in `G_F`: the image of `g ∈ G_L` acts by
`τ g`. -/
def toRangeRep (τ : ArtinRep L W) :
    ContinuousRep (absoluteGaloisGroupExtend F L σ).range ℂ W :=
  τ.toContinuousRep.res (absoluteGaloisGroupExtendEquiv F L σ rfl).symm.toContinuousMonoidHom

/-- An element `h` of the image of `G_L` in `G_F` acts by `τ` at its preimage in `G_L`. -/
theorem toRangeRep_apply (τ : ArtinRep L W) (h : (absoluteGaloisGroupExtend F L σ).range) :
    τ.toRangeRep σ h = τ ((absoluteGaloisGroupExtendEquiv F L σ rfl).symm h) := by
  refine LinearMap.ext fun w ↦ ?_
  rw [toRangeRep, ContinuousRep.res_apply, ContinuousMulEquiv.coe_toContinuousMonoidHom]
  exact toContinuousRep_apply τ _ w

/-- The image of `g ∈ G_L` in `G_F` acts by `τ g`. -/
@[simp]
theorem toRangeRep_apply_mk (τ : ArtinRep L W) (g : Field.absoluteGaloisGroup L) :
    τ.toRangeRep σ ⟨absoluteGaloisGroupExtend F L σ g, ⟨g, rfl⟩⟩ = τ g := by
  have h : (⟨absoluteGaloisGroupExtend F L σ g, ⟨g, rfl⟩⟩ :
      (absoluteGaloisGroupExtend F L σ).range) = absoluteGaloisGroupExtendEquiv F L σ rfl g :=
    Subtype.ext (coe_absoluteGaloisGroupExtendEquiv_apply F L σ rfl g).symm
  rw [toRangeRep_apply, h, ContinuousMulEquiv.symm_apply_apply]

/-- The **induced space** of an Artin representation `τ` of `L`: the continuous functions
`f : G_F → W` with `f (h * x) = τ' h (f x)` for `h` in the image of `G_L`, where `τ'` is `τ` read
on that image (`TauCeti.ArtinRep.toRangeRep`). -/
abbrev indV (τ : ArtinRep L W) : Submodule ℂ C(Field.absoluteGaloisGroup F, W) :=
  ContinuousRep.indV (absoluteGaloisGroupExtend F L σ).range (τ.toRangeRep σ)

/-- **Membership in the induced space**: a continuous function `f : G_F → W` lies in the induced
space exactly when `f (g * x) = τ g (f x)` for every `g ∈ G_L`, read in `G_F` through the
embedding. -/
theorem mem_indV_iff (τ : ArtinRep L W) (f : C(Field.absoluteGaloisGroup F, W)) :
    f ∈ indV σ τ ↔ ∀ (g : Field.absoluteGaloisGroup L) (x : Field.absoluteGaloisGroup F),
      f (absoluteGaloisGroupExtend F L σ g * x) = τ g (f x) := by
  rw [ContinuousRep.mem_indV]
  refine ⟨fun h g x ↦ ?_, fun h ⟨_, g, rfl⟩ x ↦ ?_⟩
  · simpa using h ⟨_, ⟨g, rfl⟩⟩ x
  · simpa using h g x

/-- The induced space is finite-dimensional, of dimension `[L : F] · dim W`
(`TauCeti.ArtinRep.finrank_indV`). -/
instance finiteDimensional_indV (τ : ArtinRep L W) : FiniteDimensional ℂ (indV σ τ) :=
  ContinuousRep.moduleFinite_indV _ (isOpen_range_absoluteGaloisGroupExtend F L σ)

/-- **The dimension of the induced space** is `[L : F] · dim W`. -/
theorem finrank_indV (τ : ArtinRep L W) :
    Module.finrank ℂ (indV σ τ) = Module.finrank F L * Module.finrank ℂ W := by
  rw [ContinuousRep.finrank_indV_of_finiteIndex _ (isOpen_range_absoluteGaloisGroupExtend F L σ),
    index_range_absoluteGaloisGroupExtend]

/-! ### The induced representation -/

/-- The **induction** of an Artin representation `τ` of a finite extension `L` to `F`, along an
`F`-embedding `σ : L →ₐ[F] Fˢ`: the Artin representation of `F` on the induced space
`TauCeti.ArtinRep.indV σ τ` in which `y ∈ G_F` acts by right translation,
`(y • f) x = f (x * y)`. It is the continuous induction `TauCeti.ContinuousRep.ind` from the image
of `G_L` in `G_F`. -/
def ind (τ : ArtinRep L W) : ArtinRep F (indV σ τ) :=
  ofContinuousRep (ContinuousRep.ind _ (τ.toRangeRep σ))

variable (τ : ArtinRep L W)

/-- The induced representation is the continuous induction of `τ` read on the image of `G_L`. -/
@[simp]
theorem toContinuousRep_ind :
    (τ.ind σ).toContinuousRep = ContinuousRep.ind _ (τ.toRangeRep σ) :=
  toContinuousRep_ofContinuousRep _

/-- The underlying linear representation of the induced representation is that of the continuous
induction of `τ` read on the image of `G_L`. -/
@[simp]
theorem toRepresentation_ind :
    (τ.ind σ).toRepresentation = (ContinuousRep.ind _ (τ.toRangeRep σ)).toRepresentation :=
  toRepresentation_ofContinuousRep _

/-- In the induced representation, `y ∈ G_F` acts by right translation. -/
@[simp]
theorem ind_apply_apply (y : Field.absoluteGaloisGroup F) (f : indV σ τ)
    (x : Field.absoluteGaloisGroup F) :
    ((τ.ind σ y f : indV σ τ) : C(Field.absoluteGaloisGroup F, W)) x =
      (f : C(Field.absoluteGaloisGroup F, W)) (x * y) := by
  rw [ind, ofContinuousRep_apply, ContinuousRep.ind_apply_apply]

/-! ### The kernel -/

/-- **The kernel of an induced representation**: for `W ≠ 0`, it is the normal core in `G_F` of the
image of the kernel of `τ`, the largest normal subgroup of `G_F` contained in that image. For
`W = 0` the kernel is all of `G_F` instead. This is `TauCeti.ContinuousRep.ker_ind` for the image of
`G_L` in `G_F`. -/
theorem ker_ind [Nontrivial W] :
    (τ.ind σ).ker = (τ.ker.map (absoluteGaloisGroupExtend F L σ)).normalCore := by
  rw [← ker_toRepresentation, toRepresentation_ind,
    ContinuousRep.ker_ind _ (isOpen_range_absoluteGaloisGroupExtend F L σ)]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨_, g, rfl⟩, hg, rfl⟩
    refine ⟨g, mem_ker.2 (ContinuousLinearMap.ext fun w ↦ ?_), rfl⟩
    simpa using congr($(MonoidHom.mem_ker.1 hg) w)
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨_, g, rfl⟩, MonoidHom.mem_ker.2 (LinearMap.ext fun w ↦ ?_), rfl⟩
    simpa using congr($(mem_ker.1 hg) w)

/-! ### The character -/

/-- **The character of an induced representation** is the induced class function of the character
of `τ`, read on the image of `G_L` in `G_F` through `absoluteGaloisGroupExtendEquiv`: its value at
`y` is the sum of `χ_τ (t⁻¹ y t)` over the left coset representatives `t` of that image with
`t⁻¹ y t` in it. -/
theorem character_ind :
    ⇑(τ.ind σ).character = (absoluteGaloisGroupExtend F L σ).range.indClassFun
      (τ.character ∘ (absoluteGaloisGroupExtendEquiv F L σ rfl).symm) := by
  rw [ContRepresentation.coe_character]
  refine (congrArg Representation.character (toRepresentation_ind σ τ)).trans (funext fun y ↦ ?_)
  rw [ContinuousRep.character_toRepresentation_ind _ (isOpen_range_absoluteGaloisGroupExtend F L σ)]
  congr 1
  funext h
  rw [Function.comp_apply, character_apply, Representation.character]
  congr 1
  ext w
  rw [ContinuousRep.coe_toRepresentation, toRangeRep_apply]

/-- **The character of an induced representation does not depend on the embedding**: the
inductions of `τ` along two `F`-embeddings `σ σ' : L →ₐ[F] Fˢ` have the same character. -/
theorem character_ind_eq_character_ind (σ' : L →ₐ[F] SeparableClosure F) :
    (τ.ind σ').character = (τ.ind σ).character := by
  -- The two embeddings of `G_L` into `G_F` differ by conjugation by some `γ`, and induced class
  -- functions are natural under conjugation (`Subgroup.indClassFun_mulEquiv`).
  obtain ⟨γ, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj_absoluteGaloisGroupExtend F L σ σ'
  -- Conjugation by `γ` carries the image of `G_L` along `σ` onto its image along `σ'`.
  have hφ (x : Field.absoluteGaloisGroup F) : MulAut.conj γ x ∈
      (absoluteGaloisGroupExtend F L σ').range ↔ x ∈ (absoluteGaloisGroupExtend F L σ).range := by
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, by rw [hγ, hg, MulAut.conj_apply]⟩⟩
    rw [hγ, MulAut.conj_apply] at hg
    simpa using hg
  -- The two inducing functions correspond under this conjugation.
  have hsymm {σ'' : L →ₐ[F] SeparableClosure F} {z : Field.absoluteGaloisGroup F} (h)
      (g : Field.absoluteGaloisGroup L) (hz : absoluteGaloisGroupExtend F L σ'' g = z) :
      (absoluteGaloisGroupExtendEquiv F L σ'' rfl).symm ⟨z, h⟩ = g :=
    (ContinuousMulEquiv.symm_apply_eq _).2
      (Subtype.ext ((coe_absoluteGaloisGroupExtendEquiv_apply F L σ'' rfl g).trans hz).symm)
  have hf' (y s : (absoluteGaloisGroupExtend F L σ').range) :
      (τ.character ∘ (absoluteGaloisGroupExtendEquiv F L σ' rfl).symm) (s * y * s⁻¹) =
        (τ.character ∘ (absoluteGaloisGroupExtendEquiv F L σ' rfl).symm) y := by
    simp only [Function.comp_apply, map_mul, map_inv, ContRepresentation.character_conj]
  ext y
  obtain ⟨x, rfl⟩ := (MulAut.conj γ).surjective y
  rw [character_ind, Subgroup.indClassFun_mulEquiv _ (MulAut.conj γ) hφ hf', MulAut.conj_apply,
    ContRepresentation.character_conj, character_ind]
  congr 1
  funext s
  obtain ⟨g, hg⟩ := s.property
  rw [Function.comp_apply, Function.comp_apply, hsymm _ g (by rw [hγ, hg, MulAut.conj_apply]),
    hsymm _ g hg]

/-- **Induction does not depend on the embedding**: the inductions of `τ` along two `F`-embeddings
`σ σ' : L →ₐ[F] Fˢ` are equivalent representations, since their characters agree. -/
theorem nonempty_equiv_ind (σ' : L →ₐ[F] SeparableClosure F) :
    Nonempty ((τ.ind σ).toRepresentation.Equiv (τ.ind σ').toRepresentation) :=
  (nonempty_equiv_iff_character_eq _ _).2 (character_ind_eq_character_ind σ τ σ').symm

/-- **The character of an induced representation vanishes off the conjugates of the image of
`G_L`**: if no conjugate `x⁻¹ y x` of `y ∈ G_F` lies in the image of `G_L`, then the character of
`τ.ind σ` vanishes at `y`. -/
theorem character_ind_apply_eq_zero {y : Field.absoluteGaloisGroup F}
    (hy : ∀ x : Field.absoluteGaloisGroup F,
      x⁻¹ * y * x ∉ (absoluteGaloisGroupExtend F L σ).range) :
    (τ.ind σ).character y = 0 := by
  rw [character_ind]
  exact Subgroup.indClassFun_apply_eq_zero_of_forall_conj_notMem _
    (A := (absoluteGaloisGroupExtend F L σ).range) (fun s hs ↦ absurd s.property hs) hy

/-! ### Frobenius reciprocity -/

variable (ρ : ArtinRep F V)

/-- **Frobenius reciprocity.** The intertwiners from the induced representation `τ.ind σ` to an
Artin representation `ρ` of `F` correspond linearly to the intertwiners from `τ` to the
restriction `ρ.restrict σ`: an intertwiner `φ` goes to `w ↦ φ e_w`, where `e_w` is the function
supported on the image of `G_L` with value `τ g w` at the image of `g`
(`TauCeti.ContinuousRep.indSingle`). -/
def indIntertwiningMapEquiv :
    (τ.ind σ).toRepresentation.IntertwiningMap ρ.toRepresentation ≃ₗ[ℂ]
      τ.toRepresentation.IntertwiningMap (ρ.restrict σ).toRepresentation :=
  have : IsModuleTopology ℂ (indV σ τ) := isModuleTopologyOfFiniteDimensional
  have : IsModuleTopology ℂ W := isModuleTopologyOfFiniteDimensional
  -- Intertwiners of representations of the image of `G_L` are those of `G_L`, through the
  -- surjection `G_L → (absoluteGaloisGroupExtend F L σ).range`.
  let j := (absoluteGaloisGroupExtend F L σ).rangeRestrict
  have hτ : (τ.toRangeRep σ).toRepresentation.comp j = τ.toRepresentation :=
    MonoidHom.ext fun g ↦ toRangeRep_apply_mk σ τ g
  have hρ : (ρ.toContinuousRep.res (ContinuousMonoidHom.subgroupSubtype _)).toRepresentation.comp
      j = (ρ.restrict σ).toRepresentation :=
    MonoidHom.ext fun g ↦ by simp [j]
  (Representation.Equiv.intertwiningMapCongr (.ofEq (toRepresentation_ind σ τ))
    (.ofEq (toRepresentation_toContinuousRep ρ).symm)).trans <|
    (ContinuousRep.Hom.intertwiningMapEquiv (R := ℂ)).symm.trans <|
      (ContinuousRep.indResHomLinearEquiv (isOpen_range_absoluteGaloisGroupExtend F L σ)).trans <|
        (ContinuousRep.Hom.intertwiningMapEquiv (R := ℂ)).trans <|
          (Representation.IntertwiningMap.resLinearEquivOfSurjective j
            (MonoidHom.rangeRestrict_surjective _)).trans
            (Representation.Equiv.intertwiningMapCongr (.ofEq hτ) (.ofEq hρ))

/-- Frobenius reciprocity sends an intertwiner `φ` to `w ↦ φ e_w`. -/
@[simp]
theorem indIntertwiningMapEquiv_apply
    (φ : (τ.ind σ).toRepresentation.IntertwiningMap ρ.toRepresentation) (w : W) :
    indIntertwiningMapEquiv σ τ ρ φ w =
      φ (ContinuousRep.indSingle (τ.toRangeRep σ) (isOpen_range_absoluteGaloisGroupExtend F L σ)
        w) := by
  simp [indIntertwiningMapEquiv]

/-- The inverse of Frobenius reciprocity sends an intertwiner `φ : τ → ρ.restrict σ` to
`f ↦ ∑_{x H ∈ G_F / H} ρ x (φ (f x⁻¹))`, for `H` the image of `G_L` in `G_F` and `x` the chosen
representatives of the cosets. -/
@[simp]
theorem indIntertwiningMapEquiv_symm_apply
    (φ : τ.toRepresentation.IntertwiningMap (ρ.restrict σ).toRepresentation) (f : indV σ τ) :
    (indIntertwiningMapEquiv σ τ ρ).symm φ f =
      ∑ᶠ q : Field.absoluteGaloisGroup F ⧸ (absoluteGaloisGroupExtend F L σ).range,
        ρ q.out (φ ((f : C(Field.absoluteGaloisGroup F, W)) q.out⁻¹)) := by
  simp [indIntertwiningMapEquiv]

/-- **Frobenius reciprocity for dimensions**: the intertwiners from `τ.ind σ` to `ρ` and those
from `τ` to `ρ.restrict σ` form spaces of the same dimension. -/
theorem finrank_intertwiningMap_ind :
    Module.finrank ℂ ((τ.ind σ).toRepresentation.IntertwiningMap ρ.toRepresentation) =
      Module.finrank ℂ (τ.toRepresentation.IntertwiningMap (ρ.restrict σ).toRepresentation) :=
  (indIntertwiningMapEquiv σ τ ρ).finrank_eq

open ClassFunction in
/-- **Frobenius reciprocity for characters**: `⟨χ_{ind τ}, χ_ρ⟩ = ⟨χ_τ, χ_{ρ|_L}⟩`. The left pairing
is computed on `Gal(K/F)` for a finite normal subextension `K` of `AlgebraicClosure F` containing
the Artin fields of `τ.ind σ` and `ρ`, and the right one on `Gal(K'/L)` for a finite normal
subextension `K'` of `AlgebraicClosure L` containing those of `τ` and `ρ.restrict σ`. -/
theorem characterPairing_ind {K : IntermediateField F (AlgebraicClosure F)} [Normal F K]
    [FiniteDimensional F K] {K' : IntermediateField L (AlgebraicClosure L)} [Normal L K']
    [FiniteDimensional L K'] (hind : (τ.ind σ).artinField ≤ K) (hρ : ρ.artinField ≤ K)
    (hτ : τ.artinField ≤ K') (hres : (ρ.restrict σ).artinField ≤ K') :
    characterPairing (ofCharacter ((τ.ind σ).toFinite K hind)) (ofCharacter (ρ.toFinite K hρ)) =
      characterPairing (ofCharacter (τ.toFinite K' hτ))
        (ofCharacter ((ρ.restrict σ).toFinite K' hres)) := by
  rw [← finrank_intertwiningMap_eq_characterPairing, ← finrank_intertwiningMap_eq_characterPairing,
    finrank_intertwiningMap_ind]

end ArtinRep

end TauCeti
