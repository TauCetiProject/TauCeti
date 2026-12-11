/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.ArtinRepresentation.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.NumberTheory.ArtinRepresentation.Semisimple
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Coinduced
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations

/-!
# Restriction and induction of Artin representations along a finite extension

Let `L/F` be a finite extension and `σ : L →ₐ[F] Fˢ` an `F`-embedding of `L` into the separable
closure of `F`. Through `σ` the absolute Galois group `G_L` is identified with the open subgroup
`H = (absoluteGaloisGroupExtend F L σ).range` of `G_F`, of index `[L : F]`
(`TauCeti.absoluteGaloisGroupExtend`). This file defines the restriction and induction of Artin
representations between `F` and `L` that this identification provides.

* *Restriction* `TauCeti.ArtinRep.restrict σ ρ` composes an Artin representation `ρ` of `F` with
  `G_L → G_F`. Its character is the character of `ρ` read on `G_L`, its kernel is the preimage of
  the kernel of `ρ`, and up to equivalence it does not depend on `σ`: two embeddings give
  conjugate subgroups, and characters are class functions.
* *Induction* `TauCeti.ArtinRep.ind σ τ` of an Artin representation `τ` of `L` on `W` is the
  continuous induction `TauCeti.ContinuousRep.ind` from the open subgroup `H` of `G_F`. Its
  underlying space `TauCeti.ArtinRep.IndV σ τ` consists of the continuous functions
  `f : G_F → W` with `f (h * x) = τ h (f x)` for `h ∈ H`, on which `g` acts by
  `(g • f) x = f (x * g)`. Since `G_F` is compact, this is a subspace of the normed space
  `C(G_F, W)` with the supremum norm, so `ind σ τ` is again an Artin representation on a
  finite-dimensional normed space.

The main results are the dimension formula `dim (ind σ τ) = [L : F] · dim τ`, the computation of
the kernel of `ind σ τ` as the normal core in `G_F` of the image of the kernel of `τ` when `τ` is
nonzero, Shapiro's lemma `dim (ind σ τ)^{G_F} = dim τ^{G_L}`, and Frobenius reciprocity: the
intertwiners from `restrict σ ρ` to `τ` correspond linearly to the intertwiners from `ρ` to
`ind σ τ`, by `f ↦ (v ↦ (x ↦ f (ρ x v)))` with inverse `Φ ↦ (v ↦ Φ v 1)`. Since
`TauCeti.ArtinRep.finrank_intertwiningMap_eq_characterPairing` computes the dimensions of spaces
of intertwiners as character pairings at a finite level, this is the reciprocity
`⟨χ_ρ, χ_{ind τ}⟩ = ⟨χ_{res ρ}, χ_τ⟩`.

## Main definitions

* `TauCeti.ArtinRep.restrict σ ρ`: the restriction of `ρ` to `G_L`.
* `TauCeti.ArtinRep.rangeRep σ τ`: an Artin representation `τ` of `L`, as a continuous
  representation of the image of `G_L` in `G_F`.
* `TauCeti.ArtinRep.IndV σ τ`: the space of the induced representation.
* `TauCeti.ArtinRep.ind σ τ`: the induced Artin representation.
* `TauCeti.ArtinRep.restrictIndIntertwiningMapEquiv`: Frobenius reciprocity, as a linear
  isomorphism of spaces of intertwiners.

## Main results

* `TauCeti.ArtinRep.character_restrict_apply`, `TauCeti.ArtinRep.ker_restrict`: the character
  and kernel of a restriction.
* `TauCeti.ArtinRep.nonempty_equiv_restrict`: the restrictions along two embeddings are
  equivalent.
* `TauCeti.ArtinRep.finrank_indV`: `dim (ind σ τ) = [L : F] · dim τ`.
* `TauCeti.ArtinRep.ker_ind`: for `τ` nonzero, the kernel of `ind σ τ` is the normal core of the
  image of the kernel of `τ`.
* `TauCeti.ArtinRep.finrank_invariants_ind`: Shapiro's lemma on invariants.
* `TauCeti.ArtinRep.finrank_intertwiningMap_ind`: **Frobenius reciprocity** for dimensions of
  spaces of intertwiners.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §§7.1–7.2 (induced representations and
  Frobenius reciprocity).
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10 (induction of Artin representations
  along a finite extension).
-/

public section

noncomputable section

namespace TauCeti

namespace ArtinRep

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L]
  (σ : L →ₐ[F] SeparableClosure F)
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-! ### Restriction -/

/-- **The restriction of an Artin representation of `F` to a finite extension `L`**, along the
`F`-embedding `σ : L →ₐ[F] Fˢ`: the composite of `ρ` with the embedding
`absoluteGaloisGroupExtend F L σ : G_L → G_F`. Up to equivalence it does not depend on `σ`
(`TauCeti.ArtinRep.nonempty_equiv_restrict`). -/
def restrict (ρ : ArtinRep F V) : ArtinRep L V :=
  ofContinuousRep (ρ.toContinuousRep.res (continuousAbsoluteGaloisGroupExtend F L σ))

@[simp]
theorem restrict_apply (ρ : ArtinRep F V) (g : Field.absoluteGaloisGroup L) :
    restrict σ ρ g = ρ (absoluteGaloisGroupExtend F L σ g) :=
  ContinuousLinearMap.ext fun v ↦ by simp [restrict]

/-- The underlying linear representation of a restriction is the composite with the embedding of
absolute Galois groups. -/
theorem toRepresentation_restrict (ρ : ArtinRep F V) :
    (restrict σ ρ).toRepresentation =
      ρ.toRepresentation.comp (absoluteGaloisGroupExtend F L σ) :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ by
    simp

/-- The character of a restriction is the character of `ρ` read on `G_L`. -/
theorem character_restrict_apply (ρ : ArtinRep F V) (g : Field.absoluteGaloisGroup L) :
    (restrict σ ρ).character g = ρ.character (absoluteGaloisGroupExtend F L σ g) := by
  rw [character_apply, character_apply, restrict_apply]

/-- The kernel of a restriction is the preimage of the kernel of `ρ`. -/
@[simp]
theorem ker_restrict (ρ : ArtinRep F V) :
    (restrict σ ρ).ker = ρ.ker.comap (absoluteGaloisGroupExtend F L σ) := by
  ext g
  simp

/-- The restriction of the trivial representation is trivial. -/
@[simp]
theorem restrict_trivial : restrict σ (trivial F V) = trivial L V :=
  ext fun g ↦ by simp

/-- **Restriction does not depend on the embedding**: the restrictions of `ρ` along two
`F`-embeddings of `L` into `Fˢ` are equivalent. The two embeddings of `G_L` in `G_F` differ by an
inner automorphism of `G_F`, and the character of `ρ` is a class function. -/
theorem nonempty_equiv_restrict (σ σ' : L →ₐ[F] SeparableClosure F) (ρ : ArtinRep F V) :
    Nonempty ((restrict σ ρ).toRepresentation.Equiv (restrict σ' ρ).toRepresentation) := by
  obtain ⟨γ, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj_absoluteGaloisGroupExtend F L σ σ'
  refine (nonempty_equiv_iff_character_eq _ _).2 (ContinuousMap.ext fun g ↦ ?_)
  rw [character_restrict_apply, character_restrict_apply, hγ,
    ContRepresentation.character_conj]

/-! ### The induced representation -/

/-- An Artin representation `τ` of `L`, as a continuous representation of the image
`(absoluteGaloisGroupExtend F L σ).range` of `G_L` in `G_F`: the image is isomorphic to `G_L` as
a topological group. `TauCeti.ArtinRep.ind` induces this representation to `G_F`. -/
def rangeRep (τ : ArtinRep L W) : ContinuousRep (absoluteGaloisGroupExtend F L σ).range ℂ W :=
  τ.toContinuousRep.res (absoluteGaloisGroupExtendEquiv F L σ rfl).symm.toContinuousMonoidHom

/-- The image of `g ∈ G_L` in `G_F` acts through `rangeRep` as `g` acts through `τ`. -/
theorem rangeRep_apply_apply (τ : ArtinRep L W) {h : (absoluteGaloisGroupExtend F L σ).range}
    {g : Field.absoluteGaloisGroup L} (hg : absoluteGaloisGroupExtend F L σ g = h) (w : W) :
    rangeRep σ τ h w = τ g w := by
  have : (absoluteGaloisGroupExtendEquiv F L σ rfl).symm h = g :=
    (absoluteGaloisGroupExtendEquiv F L σ rfl).symm_apply_eq.2
      (Subtype.ext (by rw [coe_absoluteGaloisGroupExtendEquiv_apply, hg]))
  rw [rangeRep, ContinuousRep.res_apply, ContinuousMulEquiv.coe_toContinuousMonoidHom, this,
    toContinuousRep_apply]

/-- **The space of the induced representation**: the continuous functions `f : G_F → W` with
`f (h * x) = τ h (f x)` for `h` in the image of `G_L` (`TauCeti.ArtinRep.mem_indV_iff`), a
subspace of the Banach space `C(G_F, W)` of continuous functions with the supremum norm. -/
abbrev IndV (τ : ArtinRep L W) : Submodule ℂ C(Field.absoluteGaloisGroup F, W) :=
  ContinuousRep.indV (absoluteGaloisGroupExtend F L σ).range (rangeRep σ τ)

/-- The functions in the space of the induced representation are those with
`f (g * x) = τ g (f x)` for every `g ∈ G_L`, acting on `G_F` through its image. -/
theorem mem_indV_iff (τ : ArtinRep L W) {f : C(Field.absoluteGaloisGroup F, W)} :
    f ∈ IndV σ τ ↔
      ∀ (g : Field.absoluteGaloisGroup L) x,
        f (absoluteGaloisGroupExtend F L σ g * x) = τ g (f x) := by
  rw [ContinuousRep.mem_indV]
  refine ⟨fun hf g x ↦ ?_, fun hf h x ↦ ?_⟩
  · rw [← rangeRep_apply_apply σ τ (h := ⟨_, g, rfl⟩) rfl]
    exact hf ⟨_, g, rfl⟩ x
  · obtain ⟨g, hg⟩ := h.property
    rw [rangeRep_apply_apply σ τ hg, ← hg]
    exact hf g x

/-- The space of the induced representation is finite-dimensional, of dimension `[L : F] · dim W`
(`TauCeti.ArtinRep.finrank_indV`). -/
instance finiteDimensional_indV (τ : ArtinRep L W) : FiniteDimensional ℂ (IndV σ τ) :=
  ContinuousRep.finite_indV _ (isOpen_range_absoluteGaloisGroupExtend F L σ)

/-- **The induced Artin representation** `Ind_{G_L}^{G_F} τ` of an Artin representation `τ` of
`L`, along the `F`-embedding `σ : L →ₐ[F] Fˢ`: the element `g` of `G_F` acts on the space
`TauCeti.ArtinRep.IndV σ τ` by `(g • f) x = f (x * g)`. -/
def ind (τ : ArtinRep L W) : ArtinRep F (IndV σ τ) :=
  ofContinuousRep (ContinuousRep.ind _ (rangeRep σ τ))

@[simp]
theorem ind_apply_apply (τ : ArtinRep L W) (g : Field.absoluteGaloisGroup F) (f : IndV σ τ)
    (x : Field.absoluteGaloisGroup F) :
    (ind σ τ g f : C(Field.absoluteGaloisGroup F, W)) x =
      (f : C(Field.absoluteGaloisGroup F, W)) (x * g) := by
  simp [ind]

/-- The underlying continuous representation of `ind σ τ` is the continuous induction of
`rangeRep σ τ`. -/
@[simp]
theorem toContinuousRep_ind (τ : ArtinRep L W) :
    (ind σ τ).toContinuousRep = ContinuousRep.ind _ (rangeRep σ τ) :=
  toContinuousRep_ofContinuousRep _

/-- **The dimension of an induced representation**: `dim (ind σ τ) = [L : F] · dim τ`. -/
theorem finrank_indV (τ : ArtinRep L W) :
    Module.finrank ℂ (IndV σ τ) = Module.finrank F L * Module.finrank ℂ W := by
  have hT := (default : (absoluteGaloisGroupExtend F L σ).range.RightTransversal).property
  have := hT.finite_right_iff.2 inferInstance
  rw [ContinuousRep.finrank_indV _ (isOpen_range_absoluteGaloisGroupExtend F L σ) hT,
    hT.card_right, index_range_absoluteGaloisGroupExtend]

/-- **The kernel of an induced representation**: for `τ` on a nonzero space, an element of `G_F`
acts trivially on `ind σ τ` exactly when all its conjugates lie in the image of the kernel of `τ`.
So the kernel of `ind σ τ` is the normal core in `G_F` of the image of `ker τ`, the largest normal
subgroup of `G_F` contained in it. On a zero space `ind σ τ` is zero and its kernel is all of
`G_F` (`TauCeti.ArtinRep.ker_eq_top_of_subsingleton`). -/
theorem ker_ind [Nontrivial W] (τ : ArtinRep L W) :
    (ind σ τ).ker = (τ.ker.map (absoluteGaloisGroupExtend F L σ)).normalCore := by
  have hH := isOpen_range_absoluteGaloisGroupExtend F L σ
  ext g
  -- Membership in the normal core is, by definition, membership of every conjugate.
  change g ∈ (ind σ τ).ker ↔ ∀ x, x * g * x⁻¹ ∈ τ.ker.map (absoluteGaloisGroupExtend F L σ)
  refine ⟨fun hg x ↦ ?_, fun hg ↦ ?_⟩
  · -- Test `g` on the translates `x⁻¹ • e_w` of the functions `e_w` supported on the image of
    -- `G_L`: the value at `x` of `g • x⁻¹ • e_w = x⁻¹ • e_w` is `e_w (x * g * x⁻¹) = w`.
    have hval (w : W) : ((ContinuousRep.indSingle (rangeRep σ τ) hH w :
        C(Field.absoluteGaloisGroup F, W))) (x * g * x⁻¹) = w := by
      have := congr(((($(mem_ker.1 hg) : IndV σ τ →L[ℂ] IndV σ τ)
        (ind σ τ x⁻¹ (ContinuousRep.indSingle (rangeRep σ τ) hH w)) :
          C(Field.absoluteGaloisGroup F, W))) x)
      rw [one_apply_eq_self, ind_apply_apply, ind_apply_apply, ind_apply_apply,
        mul_inv_cancel, ContinuousRep.indSingle_apply_of_mem _ hH w (one_mem _),
        rangeRep_apply_apply σ τ (g := 1) (map_one _), map_one] at this
      exact this
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hmem : x * g * x⁻¹ ∈ (absoluteGaloisGroupExtend F L σ).range := by
      by_contra h
      exact hw ((hval w).symm.trans (ContinuousRep.indSingle_apply_of_notMem _ hH w h))
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, mem_ker.2 (ContinuousLinearMap.ext fun w ↦ ?_), hy⟩
    have := hval w
    rw [ContinuousRep.indSingle_apply_of_mem _ hH w (hy ▸ ⟨y, rfl⟩),
      rangeRep_apply_apply σ τ (h := ⟨_, y, hy⟩) hy] at this
    simpa using this
  · refine mem_ker.2 (ContinuousLinearMap.ext fun f ↦ Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
    obtain ⟨y, hy, hxy⟩ := hg x
    have hf := (mem_indV_iff σ τ).1 f.property y x
    rw [hxy, inv_mul_cancel_right, mem_ker.1 hy] at hf
    simpa using hf

/-- The vectors of `W` fixed by the image of `G_L` in `G_F`, acting through `rangeRep`, are the
vectors fixed by `τ`. -/
theorem invariants_rangeRep (τ : ArtinRep L W) :
    (rangeRep σ τ).toRepresentation.invariants = τ.toRepresentation.invariants := by
  rw [rangeRep, ContinuousRep.toRepresentation_res, toRepresentation_toContinuousRep]
  exact Representation.invariants_comp_of_surjective _ _
    (absoluteGaloisGroupExtendEquiv F L σ rfl).symm.surjective

/-- **Shapiro's lemma on invariants**: the vectors fixed by `G_F` in the induced representation
form a space of the dimension of the space of vectors fixed by `τ`. A fixed vector of `ind σ τ`
is a constant function, whose value is fixed by `τ`. For `τ` trivial on `ℂ`, the induced
representation contains the trivial representation exactly once. -/
theorem finrank_invariants_ind (τ : ArtinRep L W) :
    Module.finrank ℂ (ind σ τ).toRepresentation.invariants =
      Module.finrank ℂ τ.toRepresentation.invariants := by
  rw [← invariants_rangeRep σ τ, ← (ContinuousRep.indInvariantsEquiv (rangeRep σ τ)).finrank_eq,
    ← toRepresentation_toContinuousRep, toContinuousRep_ind]

/-! ### Frobenius reciprocity -/

variable {σ}

/-- The intertwiner `v ↦ (x ↦ f (ρ x v))` from `ρ` to `ind σ τ` attached to an intertwiner `f`
from `restrict σ ρ` to `τ`: the forward map of
`TauCeti.ArtinRep.restrictIndIntertwiningMapEquiv`. -/
private def intertwiningMapInd {ρ : ArtinRep F V} {τ : ArtinRep L W}
    (f : (restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation) :
    ρ.toRepresentation.IntertwiningMap (ind σ τ).toRepresentation where
  toFun v := ⟨ContinuousMap.mk (fun x ↦ f (ρ x v))
      (f.toLinearMap.continuous_of_finiteDimensional.comp
        (ρ.continuous.clm_apply continuous_const)),
    (mem_indV_iff σ τ).2 fun g x ↦ by
      have := Representation.IntertwiningMap.isIntertwining _ _ f g (ρ x v)
      rw [toRepresentation_apply, toRepresentation_apply, restrict_apply] at this
      simp only [ContinuousMap.coe_mk]
      rw [map_mul ρ, mul_apply_eq_comp, this]⟩
  map_add' v w := Subtype.ext (ContinuousMap.ext fun x ↦ by simp)
  map_smul' c v := Subtype.ext (ContinuousMap.ext fun x ↦ by simp)
  isIntertwining' g := LinearMap.ext fun v ↦ Subtype.ext (ContinuousMap.ext fun x ↦ by
    simp [map_mul, mul_apply_eq_comp])

private theorem intertwiningMapInd_apply_apply {ρ : ArtinRep F V} {τ : ArtinRep L W}
    (f : (restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation) (v : V)
    (x : Field.absoluteGaloisGroup F) :
    (intertwiningMapInd f v : C(Field.absoluteGaloisGroup F, W)) x = f (ρ x v) :=
  (rfl)

/-- The intertwiner `v ↦ Φ v 1` from `restrict σ ρ` to `τ` attached to an intertwiner `Φ` from `ρ`
to `ind σ τ`: the inverse map of `TauCeti.ArtinRep.restrictIndIntertwiningMapEquiv`. -/
private def intertwiningMapRestrict {ρ : ArtinRep F V} {τ : ArtinRep L W}
    (Φ : ρ.toRepresentation.IntertwiningMap (ind σ τ).toRepresentation) :
    (restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation where
  toFun v := (Φ v : C(Field.absoluteGaloisGroup F, W)) 1
  map_add' v w := by simp
  map_smul' c v := by simp
  isIntertwining' g := LinearMap.ext fun v ↦ by
    have h := congr(($(Representation.IntertwiningMap.isIntertwining _ _ Φ
      (absoluteGaloisGroupExtend F L σ g) v) : C(Field.absoluteGaloisGroup F, W)) 1)
    have hm := (mem_indV_iff σ τ).1 (Φ v).property g 1
    simp only [toRepresentation_apply, ind_apply_apply, one_mul, mul_one] at h hm
    simp [h, hm]

/-- **Frobenius reciprocity**: the intertwiners from the restriction `restrict σ ρ` of an Artin
representation `ρ` of `F` to an Artin representation `τ` of `L` correspond linearly to the
intertwiners from `ρ` to the induced representation `ind σ τ`. An intertwiner `f` goes to
`v ↦ (x ↦ f (ρ x v))`, and `Φ` comes from `v ↦ Φ v 1`. -/
def restrictIndIntertwiningMapEquiv (ρ : ArtinRep F V) (τ : ArtinRep L W) :
    (restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation ≃ₗ[ℂ]
      ρ.toRepresentation.IntertwiningMap (ind σ τ).toRepresentation where
  toFun := intertwiningMapInd
  invFun := intertwiningMapRestrict
  map_add' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦
    Subtype.ext (ContinuousMap.ext fun _ ↦ by simp [intertwiningMapInd_apply_apply]))
  map_smul' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦
    Subtype.ext (ContinuousMap.ext fun _ ↦ by simp [intertwiningMapInd_apply_apply]))
  left_inv f := Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ by
    simp [intertwiningMapRestrict, intertwiningMapInd_apply_apply])
  right_inv Φ := Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦
    Subtype.ext (ContinuousMap.ext fun x ↦ by
      have h := congr(($(Representation.IntertwiningMap.isIntertwining _ _ Φ x v) :
        C(Field.absoluteGaloisGroup F, W)) 1)
      simp only [toRepresentation_apply, ind_apply_apply, one_mul] at h
      simp [intertwiningMapInd_apply_apply, intertwiningMapRestrict, h]))

@[simp]
theorem restrictIndIntertwiningMapEquiv_apply_apply_apply {ρ : ArtinRep F V} {τ : ArtinRep L W}
    (f : (restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation) (v : V)
    (x : Field.absoluteGaloisGroup F) :
    (restrictIndIntertwiningMapEquiv ρ τ f v : C(Field.absoluteGaloisGroup F, W)) x =
      f (ρ x v) :=
  (rfl)

@[simp]
theorem restrictIndIntertwiningMapEquiv_symm_apply_apply {ρ : ArtinRep F V} {τ : ArtinRep L W}
    (Φ : ρ.toRepresentation.IntertwiningMap (ind σ τ).toRepresentation) (v : V) :
    (restrictIndIntertwiningMapEquiv ρ τ).symm Φ v =
      (Φ v : C(Field.absoluteGaloisGroup F, W)) 1 :=
  (rfl)

/-- **Frobenius reciprocity for dimensions**: the space of intertwiners from `ρ` to `ind σ τ` has
the dimension of the space of intertwiners from `restrict σ ρ` to `τ`. Since
`TauCeti.ArtinRep.finrank_intertwiningMap_eq_characterPairing` computes both dimensions as
character pairings at finite levels, this is the reciprocity `⟨χ_ρ, χ_{ind τ}⟩ = ⟨χ_{res ρ}, χ_τ⟩`
read at those levels. -/
theorem finrank_intertwiningMap_ind (ρ : ArtinRep F V) (τ : ArtinRep L W) :
    Module.finrank ℂ (ρ.toRepresentation.IntertwiningMap (ind σ τ).toRepresentation) =
      Module.finrank ℂ ((restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation) :=
  (restrictIndIntertwiningMapEquiv ρ τ).finrank_eq.symm

end ArtinRep

end TauCeti
