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
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.NumberTheory.ArtinRepresentation.Semisimple
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Coinduced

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
`ind σ τ`, by `f ↦ (v ↦ (x ↦ f (ρ x v)))` with inverse `Φ ↦ (v ↦ Φ v 1)`, so the two spaces of
intertwiners have the same dimension. This is the coinduction form
`TauCeti.ContinuousRep.resIndHomEquiv` of Frobenius reciprocity for continuous induction. The
character-pairing form `⟨χ_ρ, χ_{ind τ}⟩ = ⟨χ_{res ρ}, χ_τ⟩` is not proved here: it would follow
through `TauCeti.ArtinRep.finrank_intertwiningMap_eq_characterPairing` once a finite level through
which `ind σ τ` factors is available.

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
  image of the kernel of `τ` (from `TauCeti.ContinuousRep.ker_toRepresentation_ind`).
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

/-- The underlying continuous representation of a restriction is the restriction of the
underlying continuous representation. -/
@[simp]
theorem toContinuousRep_restrict (ρ : ArtinRep F V) :
    (restrict σ ρ).toContinuousRep =
      ρ.toContinuousRep.res (continuousAbsoluteGaloisGroupExtend F L σ) :=
  toContinuousRep_ofContinuousRep _

/-- The underlying linear representation of a restriction is the composite with the embedding of
absolute Galois groups. -/
@[simp]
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
  rw [← ker_toRepresentation, ← toRepresentation_toContinuousRep, toContinuousRep_ind,
    ContinuousRep.ker_toRepresentation_ind _ (isOpen_range_absoluteGaloisGroupExtend F L σ)]
  -- The image of the kernel of `rangeRep σ τ` in `G_F` is the image of the kernel of `τ`.
  congr 1
  ext g
  refine ⟨fun ⟨h, hh, hhg⟩ ↦ ?_, fun ⟨y, hy, hyg⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h.property
    refine ⟨y, mem_ker.2 (ContinuousLinearMap.ext fun w ↦ ?_), hy.trans hhg⟩
    simpa [rangeRep_apply_apply σ τ hy] using LinearMap.congr_fun (MonoidHom.mem_ker.1 hh) w
  · refine ⟨⟨_, y, rfl⟩, MonoidHom.mem_ker.2 (LinearMap.ext fun w ↦ ?_), hyg⟩
    simpa [rangeRep_apply_apply σ τ (h := ⟨_, y, rfl⟩) rfl] using congr($(mem_ker.1 hy) w)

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

/-- The intertwiners from `restrict σ ρ` to `τ` are the intertwiners from the restriction of `ρ`
to the image of `G_L` in `G_F` to `rangeRep σ τ`, with the same underlying linear maps. -/
private def restrictIntertwiningMapEquivRange (ρ : ArtinRep F V) (τ : ArtinRep L W) :
    (restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation ≃ₗ[ℂ]
      Representation.IntertwiningMap
        (ρ.toContinuousRep.res (ContinuousMonoidHom.subgroupSubtype _)).toRepresentation
        (rangeRep σ τ).toRepresentation where
  toFun f := LinearMap.intertwiningMap_of_isIntertwiningMap _ _ f.toLinearMap fun h v ↦ by
    obtain ⟨g, hg⟩ := h.property
    have := Representation.IntertwiningMap.isIntertwining _ _ f g v
    simp only [toRepresentation_apply, restrict_apply, hg] at this
    simpa [rangeRep_apply_apply σ τ hg] using this
  invFun f := LinearMap.intertwiningMap_of_isIntertwiningMap _ _ f.toLinearMap fun g v ↦ by
    have := Representation.IntertwiningMap.isIntertwining _ _ f ⟨_, g, rfl⟩ v
    simpa [rangeRep_apply_apply σ τ (h := ⟨_, g, rfl⟩) rfl] using this
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  left_inv _ := (rfl)
  right_inv _ := (rfl)

/-- Frobenius reciprocity `TauCeti.ContinuousRep.resIndHomEquiv` applied to an intertwiner `f`
from the restriction of `ρ` to the image of `G_L` to `rangeRep σ τ`, bundled as a morphism of
continuous representations, sends `v` to the function `x ↦ f (ρ x v)`. -/
private theorem resIndHomEquiv_mk_apply_apply (ρ : ArtinRep F V) (τ : ArtinRep L W)
    (f : Representation.IntertwiningMap
      (ρ.toContinuousRep.res (ContinuousMonoidHom.subgroupSubtype _)).toRepresentation
      (rangeRep σ τ).toRepresentation)
    (v : V) (x : Field.absoluteGaloisGroup F) :
    (ContinuousRep.resIndHomEquiv
      { toIntertwiningMap := f
        cont := (f.toLinearMap : V →ₗ[ℂ] W).continuous_of_finiteDimensional } v :
      C(Field.absoluteGaloisGroup F, W)) x = f (ρ x v) :=
  (ContinuousRep.resIndHomEquiv_apply_apply_apply _ v x).trans
    (congr_arg f (toContinuousRep_apply ρ x v))

/-- **Frobenius reciprocity**: the intertwiners from the restriction `restrict σ ρ` of an Artin
representation `ρ` of `F` to an Artin representation `τ` of `L` correspond linearly to the
intertwiners from `ρ` to the induced representation `ind σ τ`. An intertwiner `f` goes to
`v ↦ (x ↦ f (ρ x v))`, and `Φ` comes from `v ↦ Φ v 1`. This is the coinduction form
`TauCeti.ContinuousRep.resIndHomEquiv` of Frobenius reciprocity for continuous induction, read
through the identification of `G_L` with its image in `G_F`. -/
def restrictIndIntertwiningMapEquiv (ρ : ArtinRep F V) (τ : ArtinRep L W) :
    (restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation ≃ₗ[ℂ]
      ρ.toRepresentation.IntertwiningMap (ind σ τ).toRepresentation :=
  (restrictIntertwiningMapEquivRange ρ τ).trans
    { toFun f := LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        (ContinuousRep.resIndHomEquiv
          { toIntertwiningMap := f
            cont := (f.toLinearMap : V →ₗ[ℂ] W).continuous_of_finiteDimensional }).toLinearMap
        fun g v ↦ Subtype.ext (ContinuousMap.ext fun x ↦ by simp [map_mul, mul_apply_eq_comp])
      invFun Φ := (ContinuousRep.resIndHomEquiv.symm
        { toIntertwiningMap := LinearMap.intertwiningMap_of_isIntertwiningMap _ _ Φ.toLinearMap
            fun g v ↦ by simpa [ind] using Representation.IntertwiningMap.isIntertwining _ _ Φ g v
          cont := Φ.toLinearMap.continuous_of_finiteDimensional }).toIntertwiningMap
      map_add' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦
        Subtype.ext (ContinuousMap.ext fun _ ↦ by
          -- Evaluate through `f` itself, not the morphism literal the generic lemma would leave.
          simp [resIndHomEquiv_mk_apply_apply, -ContinuousRep.resIndHomEquiv_apply_apply_apply]))
      map_smul' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦
        Subtype.ext (ContinuousMap.ext fun _ ↦ by
          simp [resIndHomEquiv_mk_apply_apply, -ContinuousRep.resIndHomEquiv_apply_apply_apply]))
      left_inv f := congr_arg ContinuousRep.Hom.toIntertwiningMap
        (ContinuousRep.resIndHomEquiv.symm_apply_apply _)
      right_inv Φ := Representation.IntertwiningMap.ext (congr_arg
        (fun Ψ : ContinuousRep.Hom _ _ ↦ Ψ.toLinearMap)
        (ContinuousRep.resIndHomEquiv.apply_symm_apply _)) }

@[simp]
theorem restrictIndIntertwiningMapEquiv_apply_apply_apply {ρ : ArtinRep F V} {τ : ArtinRep L W}
    (f : (restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation) (v : V)
    (x : Field.absoluteGaloisGroup F) :
    (restrictIndIntertwiningMapEquiv ρ τ f v : C(Field.absoluteGaloisGroup F, W)) x =
      f (ρ x v) :=
  (ContinuousRep.resIndHomEquiv_apply_apply_apply _ v x).trans
    (congr_arg f (toContinuousRep_apply ρ x v))

@[simp]
theorem restrictIndIntertwiningMapEquiv_symm_apply_apply {ρ : ArtinRep F V} {τ : ArtinRep L W}
    (Φ : ρ.toRepresentation.IntertwiningMap (ind σ τ).toRepresentation) (v : V) :
    (restrictIndIntertwiningMapEquiv ρ τ).symm Φ v =
      (Φ v : C(Field.absoluteGaloisGroup F, W)) 1 :=
  ContinuousRep.resIndHomEquiv_symm_apply_apply _ v

/-- **Frobenius reciprocity for dimensions**: the space of intertwiners from `ρ` to `ind σ τ` has
the dimension of the space of intertwiners from `restrict σ ρ` to `τ`. -/
theorem finrank_intertwiningMap_ind (ρ : ArtinRep F V) (τ : ArtinRep L W) :
    Module.finrank ℂ (ρ.toRepresentation.IntertwiningMap (ind σ τ).toRepresentation) =
      Module.finrank ℂ ((restrict σ ρ).toRepresentation.IntertwiningMap τ.toRepresentation) :=
  (restrictIndIntertwiningMapEquiv ρ τ).finrank_eq.symm

end ArtinRep

end TauCeti
