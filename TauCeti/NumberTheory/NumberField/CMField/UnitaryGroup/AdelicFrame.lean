/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator

/-!
# Hermitian spaces with an adelic frame over a CM field

Let `E` be a CM field with complex conjugation `x ↦ conj x`, `E_∞ = ∏_w E_w` its infinite adeles and
`𝔸_f` its finite adeles, with the conjugation transported to both
(`NumberField.IsCMField.infiniteAdeleConj`, `NumberField.IsCMField.finiteAdeleConj`). On `E_∞` it
acts within each completion `E_w`, every infinite place of a CM field being its own conjugate. On
`𝔸_f` it carries the completion at a finite place `w` to the completion at the conjugate place
`conj w` (`IsDedekindDomain.FiniteAdeleRing.star_apply_conjPlace`), and these are two different
completions when `conj w ≠ w`, that is when the place of `E⁺` below `w` splits in `E`. An adelic
matrix is written by its archimedean and finite components, so `GL_n(𝔸)` is
`GL_n(E_∞) × GL_n(𝔸_f)` (Mathlib's `Matrix.GeneralLinearGroup.prodEquiv` identifies the two).
For a finite index set `ι` of size `n` and a sign vector `s ∈ {±1}^ι`, used at every infinite
place, `G(s) = G_∞(s) × G_f` is the adelic unitary group (`TauCeti.adelicUnitaryGroup`), where
`G_∞(s) = U(diag s)(E_∞)` and `G_f = U(1_n)(𝔸_f)`. This file defines:

* a **hermitian space with an adelic frame of signs `s`**, a pair `V = (J, x)` of a matrix
  `J ∈ M_n(E)` and `x ∈ GL_n(𝔸)` with `x* J x = diag(s)` at the infinite places and
  `x* J x = 1_n` at the finite places: the frame `x` pulls the form of `J` back to `diag(s)` and
  to `1_n`, sending the model coordinates to the space with Gram matrix `J`. Thus the hermitian
  form `h_J(u, v) = (conj u)ᵀ J v` on `E^n` has signature `(p, n - p)` at every infinite place and
  is isometric to the standard form `⟨1, …, 1⟩` at every finite place of `E⁺` (see below for the
  places of `E⁺` that split in `E`);
* its **rational points**: `γ ↦ x⁻¹ γ x` embeds `U(J)(E⁺) = {γ ∈ GL_n(E) : γ* J γ = J}` in
  `G(s)`, with image `Γ_V`, and `Γ_{V,f}` is the image of `Γ_V` in `G_f`;
* its **lattice** `Λ_V = {y ∈ E^n : (x⁻¹ y)_f ∈ Ô^n}`, an `𝓞_E`-submodule of `E^n`;
* the **moved space** `V · g = (J, x g)` for `g ∈ G(s)`, a right action of `G(s)` on the spaces
  of signs `s`, which conjugates the rational points;
* the **standard space** `I_n = (1_n, 1)`, of signs `(1, …, 1)`, whose lattice is `𝓞_E^n`.

The matrix `J` of a space is hermitian and invertible.

No CM type enters the definitions: at an infinite place `w` the conjugation of `E` extends to the
completion `E_w`, and read in `ℂ` through either embedding inducing `w` it is complex conjugation
(`NumberField.InfiniteAdeleRing.extensionEmbedding_star_apply`), so the condition
`x* J x = diag(s)` at `w` is the same for both identifications of `E_w` with `ℂ`.

At the finite places the frame equation `x* J x = 1_n` is not a condition on each component of `x`
separately: its component at a finite place `w` reads `σ(x_{conj w})ᵀ J x_w = 1_n`, where
`σ : E_{conj w} ≃ E_w` extends the conjugation of `E`. When `conj w = w`, that is when the place of
`E⁺` below `w` does not split in `E`, this says that `x_w` is an isometry from the standard form to
the form of `J` over `E_w`. When `conj w ≠ w`, that is when the place of `E⁺` below `w` splits in
`E`, the equation couples the two components `x_w` and `x_{conj w}`: it determines `x_{conj w}`
from `x_w`, the equation at `conj w` being equivalent to that at `w`.

## Main definitions

* `TauCeti.FramedHermitianSpace E s`: the hermitian spaces with an adelic frame of signs `s`.
* `TauCeti.FramedHermitianSpace.castSigns`: the same space read with signs `s'`, given `s = s'`.
* `TauCeti.FramedHermitianSpace.rationalEmbedding`, `rationalPoints`, `finiteRationalPoints`:
  the embedding `γ ↦ x⁻¹ γ x` and the groups `Γ_V` and `Γ_{V,f}`, and
  `TauCeti.FramedHermitianSpace.infiniteRationalEmbedding`, `finiteRationalEmbedding`: the
  components `γ ↦ x_∞⁻¹ γ x_∞` and `γ ↦ x_f⁻¹ γ x_f` of the embedding.
* `TauCeti.FramedHermitianSpace.adelicFrame`: the frame as one matrix in `GL_n(𝔸)`.
* `TauCeti.FramedHermitianSpace.gramForm`, `TauCeti.FramedHermitianSpace.gramDual`: the
  Hermitian pairing `h_J` on `E^n` and the integral dual of an `𝓞_E`-submodule for it.
* `TauCeti.FramedHermitianSpace.lattice`: the lattice `Λ_V`.
* `TauCeti.FramedHermitianSpace.frameCoords`: the frame coordinates `u ↦ x u` of `𝔸^ι`, an
  additive homeomorphism `E_∞^ι × 𝔸_f^ι ≃ₜ+ 𝔸[E]^ι`.
* `TauCeti.FramedHermitianSpace.rationalCoords`: the rational coordinates `g ↦ x g x⁻¹` of
  `G(s)` in `M_n(E_∞) × M_n(𝔸_f)`, a monoid homomorphism.
* The right action `V · g` of `G(s)`, as a `MulAction` of `G(s)ᵐᵒᵖ`.
* `TauCeti.FramedHermitianSpace.standard E ι`: the standard space `I_n`.

## Main results

* `TauCeti.FramedHermitianSpace.mem_finiteRationalPoints_iff`: `Γ_{V,f}` consists of the
  `x_f⁻¹ γ x_f`, `TauCeti.FramedHermitianSpace.finiteRationalPoints_eq_map`: it is the image of
  `Γ_V` in `G_f`, `TauCeti.FramedHermitianSpace.rationalPointsEquiv`: the group isomorphism
  `U(J)(E⁺) ≃* Γ_V`, and `TauCeti.FramedHermitianSpace.rationalPointsEquivFinite`: the bijection
  `Γ_V ≃ Γ_{V,f}`, `γ ↦ γ_f`.
* `TauCeti.FramedHermitianSpace.proj_finiteRationalEmbedding`: the component at a finite place `w`
  of `x_f⁻¹ γ x_f` is `x_w⁻¹ γ x_w`.
* `TauCeti.FramedHermitianSpace.inv_frame_snd_mul_map_mul_frame_snd_mem_iff`: for two
  spaces, `x_f⁻¹ z x'_f` lies in `G_f` exactly when `z* J z = J'`;
  `TauCeti.FramedHermitianSpace.inv_frame_fst_mul_map_mul_frame_fst_mem_iff`: the same for
  `x_∞⁻¹ z x'_∞` and `G_∞(s)`, for two spaces of signs `s`.
* `TauCeti.FramedHermitianSpace.exists_rationalEmbedding_eq_conj`: for two spaces of the same signs,
  a rational isometry becomes conjugation by an element of `G(s)`.
* `TauCeti.FramedHermitianSpace.isHermitian_gram`, `TauCeti.FramedHermitianSpace.isUnit_gram`: the
  matrix `J` of a space is hermitian and invertible, and so are the matrices `J x_∞` and `J x_f`
  (`TauCeti.FramedHermitianSpace.isUnit_gram_map_mul_frame_fst`,
  `TauCeti.FramedHermitianSpace.isUnit_gram_map_mul_frame_snd`);
  `TauCeti.FramedHermitianSpace.posDef_map_gram`: for a definite frame it is positive definite at
  every complex embedding.
* `TauCeti.FramedHermitianSpace.star_inv_frame_fst_mul_diagonal`,
  `TauCeti.FramedHermitianSpace.star_inv_frame_snd`: the frame equations as
  `(x_∞⁻¹)* diag(s) = J x_∞` and `(x_f⁻¹)* = J x_f`, and
  `TauCeti.FramedHermitianSpace.inv_frame_fst_mul_inv_gram_map_mul_inv_star`,
  `TauCeti.FramedHermitianSpace.inv_frame_snd_mul_inv_gram_map_mul_inv_star`: their inverses
  `x_∞⁻¹ J⁻¹ (x_∞*)⁻¹ = diag(s)` and `x_f⁻¹ J⁻¹ (x_f*)⁻¹ = 1`;
  `TauCeti.FramedHermitianSpace.algebraMap_star_dotProduct_gram_mulVec_of_star_mul`,
  `TauCeti.FramedHermitianSpace.algebraMap_star_dotProduct_gram_mulVec`,
  `TauCeti.FramedHermitianSpace.algebraMap_finiteAdele_star_dotProduct_gram_mulVec`: the Gram
  pairing in general, infinite, and finite inverse-frame coordinates, and for matrices
  `TauCeti.FramedHermitianSpace.conjTranspose_inv_mul_mul_of_star_mul`: `(P⁻¹ u)* D (P⁻¹ v) =
  u* J v` whenever `P* J P = D`.
* `TauCeti.FramedHermitianSpace.gram_eq_of_frame_snd_eq`,
  `TauCeti.FramedHermitianSpace.signs_eq_of_frame_eq`: the finite frame determines `J`, and the
  frame determines the signs.
* `TauCeti.FramedHermitianSpace.gramForm_eq_sum`: the Gram pairing as a double sum.
* `TauCeti.FramedHermitianSpace.gramForm_eq_zero_of_forall_apply_eq_zero`,
  `TauCeti.FramedHermitianSpace.forall_gramForm_eq_zero_iff_of_support`: orthogonality for the Gram
  pairing read off the supports of the vectors.
* `TauCeti.FramedHermitianSpace.rationalEmbedding_injective`: `γ ↦ x⁻¹ γ x` is injective.
* `TauCeti.FramedHermitianSpace.rationalPoints_smul`: `Γ_{V·g} = g⁻¹ Γ_V g`, and
  `TauCeti.FramedHermitianSpace.finiteRationalPoints_smul`: `Γ_{V·g, f} = g_f⁻¹ Γ_{V,f} g_f`.
* `TauCeti.FramedHermitianSpace.exists_nsmul_mulVec_mem_lattice_smul`: for a compact set `Ω` of
  `G_f` there is `N ≠ 0` such that a rational point `γ` with `(x⁻¹ γ x)_f ∈ Ω` maps the lattice of
  `V · x` into `N⁻¹` times itself.
* `TauCeti.FramedHermitianSpace.rationalCoords_rationalEmbedding`: the rational coordinates of
  `x⁻¹ γ x` are the images of `γ`.
* `TauCeti.FramedHermitianSpace.mem_finiteRationalPoints_standard_iff`: `Γ_{I_n,f}` consists of
  the elements of `G_f` with entries in `E` (adapted from grh-lean `New.mem_stdRatPoints_iff`).
* `TauCeti.FramedHermitianSpace.mem_lattice_standard_iff`: the lattice of `I_n` is `𝓞_E^n`.
* `TauCeti.FramedHermitianSpace.coe_finiteRationalEmbedding_standard`,
  `TauCeti.FramedHermitianSpace.coe_infiniteRationalEmbedding_standard`: the rational embeddings of
  `I_n` map the matrix entries.
* `TauCeti.FramedHermitianSpace.mem_lattice_iff_of_frame_snd_eq_mul`: if the finite frame is
  `B k` with `k ∈ GL_n(Ô)`, the lattice is the set of vectors with integral coordinates in `B`.
* `TauCeti.FramedHermitianSpace.forall_col_mem_lattice_iff`: the columns of a (possibly
  rectangular) matrix `Y` lie in `Λ_V` exactly when all entries of `x_f⁻¹ Y` are integral finite
  adeles (adapted from Tau Ceti PR #51030 by sqrt-of-2).
* `TauCeti.FramedHermitianSpace.frame_smul_ofFinite_fst`,
  `TauCeti.FramedHermitianSpace.frame_smul_ofFinite_snd`: moving `V` by `(1, g)` keeps `x_∞` and
  replaces `x_f` by `x_f g`.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §§2, 4.

## Attribution

The objects defined here follow `New.Space`, `New.Space.ratEmbed`, `New.Space.Γ`,
`New.Space.Γf`, `New.Space.baseLattice`, `New.stdSpace` and `New.Space.move`, and the statements on
the Gram matrix follow `New.Space.isUnit_J` and `New.Space.isHermitian_J`, in the files
`src/Lib/Adelic/Unitary/Defs.lean`, `src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean` and
`src/Lib/Adelic/Unitary/GramMatrix.lean` of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC); the formalization here is independent of that code.

The lemma `TauCeti.FramedHermitianSpace.inv_frame_snd_mul_map_mul_frame_snd_mem_iff` is adapted
from `New.Space.mem_U_one_iff_gram_eq` in `src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). The lemma
`TauCeti.FramedHermitianSpace.exists_rationalEmbedding_eq_conj` is adapted from
`New.Space.exists_x_eq_and_ratEmbed_conj_eq` in `src/Lib/Adelic/Landherr.lean` of the same
repository.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped ComplexOrder NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-! ### Hermitian spaces with an adelic frame -/

/-- A **hermitian space with an adelic frame of signs `s`** over a CM field `E`: a matrix
`J ∈ M_n(E)`, the Gram matrix of the hermitian form `h_J(u, v) = (conj u)ᵀ J v` on `E^n`,
together with an adelic matrix `x ∈ GL_n(𝔸)`, given by its components in `GL_n(E_∞)` and
`GL_n(𝔸_f)`, such that `x* J x = diag(s)` at the infinite places and `x* J x = 1_n` at the finite
places. The matrix `J` is then hermitian and invertible (`isHermitian_gram`, `isUnit_gram`). -/
@[ext]
structure FramedHermitianSpace (s : ι → ℤˣ) where
  /-- The Gram matrix `J` of the hermitian form. -/
  gram : Matrix ι ι E
  /-- The adelic frame `x`, by its archimedean and finite components. -/
  frame : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]
  /-- At the infinite places the frame pulls the form of `J` back to that of `diag(s)`: it sends
  the model coordinates into the space with Gram matrix `J`, preserving the forms. -/
  star_mul_gram_mul_fst : star (frame.1 : Matrix ι ι (InfiniteAdeleRing E)) *
      gram.map (algebraMap E (InfiniteAdeleRing E)) * frame.1 =
    diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)
  /-- At the finite places the frame pulls the form of `J` back to the standard form `1_n`: it
  sends the model coordinates into the space with Gram matrix `J`, preserving the forms. -/
  star_mul_gram_mul_snd :
    star (frame.2 : Matrix ι ι 𝔸ᶠ[E]) * gram.map (algebraMap E 𝔸ᶠ[E]) * frame.2 = 1

namespace FramedHermitianSpace

variable {E} {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- **The Gram matrix of a space with an adelic frame is hermitian**: by the archimedean frame
equation `x* J x = diag(s)`, its image over the infinite adeles is self-adjoint. -/
theorem isHermitian_gram : V.gram.IsHermitian :=
  isHermitian_of_star_mul_map_mul_eq_diagonal (algebraMap E (InfiniteAdeleRing E))
    (fun x ↦ algebraMap_star_comm x) s V.star_mul_gram_mul_fst

/-- **The Gram matrix of a space with an adelic frame is invertible**: the archimedean frame pulls
its image over the infinite adeles back to the invertible `diag(s)`. -/
theorem isUnit_gram : IsUnit V.gram :=
  isUnit_of_star_mul_map_mul_eq_diagonal (algebraMap E (InfiniteAdeleRing E)) s
    V.star_mul_gram_mul_fst

/-- The space `V` with its signs rewritten along an equality `s = s'`: the same Gram matrix and
frame. -/
def castSigns {s' : ι → ℤˣ} (h : s = s') : FramedHermitianSpace E s' where
  gram := V.gram
  frame := V.frame
  star_mul_gram_mul_fst := h ▸ V.star_mul_gram_mul_fst
  star_mul_gram_mul_snd := V.star_mul_gram_mul_snd

/-- Rewriting the signs keeps the Gram matrix. -/
@[simp]
theorem gram_castSigns {s' : ι → ℤˣ} (h : s = s') : (V.castSigns h).gram = V.gram := (rfl)

/-- Rewriting the signs keeps the frame. -/
@[simp]
theorem frame_castSigns {s' : ι → ℤˣ} (h : s = s') : (V.castSigns h).frame = V.frame := (rfl)

/-- Rewriting the signs along `rfl` gives back the space. -/
@[simp]
theorem castSigns_rfl : V.castSigns rfl = V := (rfl)

/-- The matrix `J x_∞` is invertible. -/
theorem isUnit_gram_map_mul_frame_fst :
    IsUnit (V.gram.map (algebraMap E (InfiniteAdeleRing E)) * (V.frame.1 : Matrix ι ι _)) :=
  (V.isUnit_gram.map (algebraMap E (InfiniteAdeleRing E)).mapMatrix).mul V.frame.1.isUnit

/-- The matrix `J x_f` is invertible. -/
theorem isUnit_gram_map_mul_frame_snd :
    IsUnit (V.gram.map (algebraMap E 𝔸ᶠ[E]) * (V.frame.2 : Matrix ι ι _)) :=
  (V.isUnit_gram.map (algebraMap E 𝔸ᶠ[E]).mapMatrix).mul V.frame.2.isUnit

/-- At the infinite places, the frame equation `x* J x = diag(s)` gives `(x⁻¹)* diag(s) = J x`. -/
theorem star_inv_frame_fst_mul_diagonal :
    star (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
        diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) =
      V.gram.map (algebraMap E _) * (↑V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)) :=
  Units.star_inv_mul_eq_of_star_mul_mul_eq V.star_mul_gram_mul_fst

/-- At the finite places, the frame equation `x* J x = 1` gives `(x⁻¹)* = J x`. -/
theorem star_inv_frame_snd :
    star (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) =
      V.gram.map (algebraMap E _) * (↑V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) :=
  (Matrix.mul_one _).symm.trans (Units.star_inv_mul_eq_of_star_mul_mul_eq V.star_mul_gram_mul_snd)

/-- **The finite frame determines the Gram matrix**: spaces with the same finite frame, of any
signs, have the same Gram matrix, since `x_f* J x_f = 1`. -/
theorem gram_eq_of_frame_snd_eq {s' : ι → ℤˣ} {V : FramedHermitianSpace E s}
    {V' : FramedHermitianSpace E s'} (h : V.frame.2 = V'.frame.2) : V.gram = V'.gram := by
  have hJ := V.star_inv_frame_snd
  rw [h, V'.star_inv_frame_snd] at hJ
  exact Matrix.map_injective
    (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E))
    (V'.frame.2.isUnit.mul_right_cancel hJ).symm

/-- **The frame determines the signs**: spaces with the same frame have the same signs, since the
finite frame determines the Gram matrix `J` and `x_∞* J x_∞ = diag(s)`. -/
theorem signs_eq_of_frame_eq {s' : ι → ℤˣ} {V : FramedHermitianSpace E s}
    {V' : FramedHermitianSpace E s'} (h : V.frame = V'.frame) : s = s' := by
  have hd := V.star_mul_gram_mul_fst
  rw [h, gram_eq_of_frame_snd_eq (congrArg Prod.snd h), V'.star_mul_gram_mul_fst] at hd
  funext i
  have hi : algebraMap E (InfiniteAdeleRing E) ((s' i : ℤ) : E) =
      algebraMap E (InfiniteAdeleRing E) ((s i : ℤ) : E) := by
    simpa only [map_intCast] using congrFun (diagonal_injective hd) i
  exact (Units.ext (Int.cast_injective ((algebraMap E (InfiniteAdeleRing E)).injective hi))).symm

/-- At the infinite places, `x⁻¹ J⁻¹ (x*)⁻¹ = diag(s)`: the inverse of the frame equation
`x* J x = diag(s)`. -/
theorem inv_frame_fst_mul_inv_gram_map_mul_inv_star :
    (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E))⁻¹ * V.gram⁻¹.map (algebraMap E _) *
        (star (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)))⁻¹ =
      diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E) := by
  have h := congrArg Inv.inv V.star_mul_gram_mul_fst
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    ← map_nonsing_inv_of_isUnit _ V.isUnit_gram,
    inv_eq_left_inv (diagonal_intCast_units_mul_self (R := InfiniteAdeleRing E) s)] at h

/-- At the finite places, `x⁻¹ J⁻¹ (x*)⁻¹ = 1`: the inverse of the frame equation `x* J x = 1`. -/
theorem inv_frame_snd_mul_inv_gram_map_mul_inv_star :
    (V.frame.2 : Matrix ι ι 𝔸ᶠ[E])⁻¹ * V.gram⁻¹.map (algebraMap E _) *
        (star (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]))⁻¹ = 1 := by
  have h := congrArg Inv.inv V.star_mul_gram_mul_snd
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    ← map_nonsing_inv_of_isUnit _ V.isUnit_gram, inv_one] at h

/-- The moved finite frame still pulls the finite Gram form back to the identity form. -/
theorem star_mul_gram_mul_finiteFrame (g : finiteAdelicUnitaryGroup E ι) :
    star (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) * V.gram.map (algebraMap E 𝔸ᶠ[E]) *
      (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) = 1 :=
  star_mul_mul_mul_eq_of_mem_unitaryGroupOf V.star_mul_gram_mul_snd
    (unitaryGroupOf_one.ge g.property)

/-! ### The frame as one adelic matrix -/

/-- The frame of a space with an adelic frame, as one matrix in `GL_n(𝔸)`. -/
def adelicFrame : GL ι 𝔸[E] :=
  (prodEquivGL ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm V.frame

/-- The adelic frame is the element of `GL_n(𝔸)` whose components are those of the frame. -/
theorem adelicFrame_def :
    V.adelicFrame = (prodEquivGL ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm V.frame :=
  (rfl)

/-- The archimedean component of the adelic frame is `x_∞`. -/
@[simp]
theorem map_fst_adelicFrame :
    GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) V.adelicFrame = V.frame.1 :=
  unitsMap_fst_prodEquivGL_symm V.frame

/-- The finite component of the adelic frame is `x_f`. -/
@[simp]
theorem map_snd_adelicFrame :
    GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) V.adelicFrame = V.frame.2 :=
  unitsMap_snd_prodEquivGL_symm V.frame

/-! ### The Gram pairing -/

/-- The Hermitian pairing `h_J(u, v) = (conj u)ᵀ J v` of the rational Gram matrix,
conjugate-linear in its first argument. -/
def gramForm : (ι → E) →ₛₗ[((complexConj E).restrictScalars ℚ).toRingHom] (ι → E) →ₗ[E] E :=
  Matrix.toLinearMapₛₗ₂' E ((complexConj E).restrictScalars ℚ).toRingHom (RingHom.id E) V.gram

/-- The Gram pairing in rational coordinates. -/
@[simp] theorem gramForm_apply (x y : ι → E) : V.gramForm x y = star x ⬝ᵥ (V.gram *ᵥ y) := by
  have hconj (a : E) : ((complexConj E).restrictScalars ℚ).toRingHom a = star a :=
    (star_eq_complexConj a).symm
  simp only [gramForm, Matrix.toLinearMapₛₗ₂'_apply, dotProduct, mulVec, Finset.mul_sum,
    hconj, RingHom.id_apply, smul_eq_mul, Pi.star_apply, mul_comm, mul_left_comm]

/-- Conjugating the Gram pairing swaps its arguments.

Not `@[simp]`: `simp` rewrites `star` on `E` to `complexConj E`
(`NumberField.IsCMField.star_eq_complexConj`), so the left-hand side is not in simp
normal form and the `simpNF` linter rejects the attribute. -/
theorem star_gramForm (x y : ι → E) : star (V.gramForm x y) = V.gramForm y x := by
  simpa only [gramForm_apply] using V.isHermitian_gram.star_dotProduct_mulVec_comm x y

/-- The rational Gram pairing is reflexive: orthogonality is symmetric. -/
theorem isRefl_gramForm : V.gramForm.IsRefl := fun x y h ↦ by
  rw [← V.star_gramForm x y, h, star_zero]

/-- The Gram pairing as a double sum over the entries of `J`. -/
theorem gramForm_eq_sum (x y : ι → E) :
    V.gramForm x y = ∑ r, ∑ r', star (x r) * (V.gram r r' * y r') := by
  simp only [gramForm_apply, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]

/-- If for every nonzero entry `J r r'` the coordinate `r` of `x` or the coordinate `r'` of `y`
vanishes, then `x` and `y` are orthogonal. -/
theorem gramForm_eq_zero_of_forall_apply_eq_zero {x y : ι → E}
    (h : ∀ r r', V.gram r r' ≠ 0 → x r = 0 ∨ y r' = 0) : V.gramForm x y = 0 := by
  rw [gramForm_eq_sum]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
  by_cases h0 : V.gram r r' = 0
  · rw [h0, zero_mul, mul_zero]
  · rcases h r r' h0 with hx | hy
    · rw [hx, star_zero, zero_mul]
    · rw [hy, mul_zero, mul_zero]

/-- The rational Gram pairing is nondegenerate. -/
theorem nondegenerate_gramForm : V.gramForm.Nondegenerate := by
  have hd : V.gram.Nondegenerate :=
    .of_det_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit_gram).ne_zero
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ hd.eq_zero_of_ortho' fun z ↦ ?_⟩
  · have h : star x = 0 := hd.eq_zero_of_ortho fun z ↦ by simpa only [gramForm_apply] using hx z
    simpa using h
  · simpa only [gramForm_apply, star_star] using hy (star z)

/-- **Orthogonality to the vectors supported on a set of coordinates.** Suppose `J` pairs the
coordinates in `P` only with those in `Q`, and those outside `P` only with those outside `Q`. Then a
vector is orthogonal to all vectors supported on `Q` exactly when it vanishes on `P`. -/
theorem forall_gramForm_eq_zero_iff_of_support {P Q : Set ι}
    (hPQ : ∀ r r', V.gram r r' ≠ 0 → (r ∈ P ↔ r' ∈ Q)) {γ : ι → E} :
    (∀ z : ι → E, (∀ r ∉ Q, z r = 0) → V.gramForm γ z = 0) ↔ ∀ r ∈ P, γ r = 0 := by
  classical
  constructor
  · intro h
    -- The part of `γ` on `P` is orthogonal to every vector, so it vanishes.
    have h0 : P.indicator γ = 0 := V.nondegenerate_gramForm.1 _ fun z ↦ by
      -- Its pairing with `z` is the pairing of `γ` with the part of `z` on `Q`.
      refine Eq.trans ?_ (h (Q.indicator z) (by simp +contextual))
      rw [gramForm_eq_sum, gramForm_eq_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
      by_cases h0 : V.gram r r' = 0
      · simp [h0]
      · by_cases hr : r ∈ P
        · simp [hr, (hPQ r r' h0).1 hr]
        · simp [hr, mt (hPQ r r' h0).2 hr]
    intro r hr
    simpa [hr] using congrFun h0 r
  · refine fun h z hz ↦ V.gramForm_eq_zero_of_forall_apply_eq_zero fun r r' h0 ↦ ?_
    by_cases hr : r ∈ P
    · exact .inl (h r hr)
    · exact .inr (hz r' (mt (hPQ r r' h0).2 hr))

/-- Over any star `E`-algebra `R` in which an invertible matrix `P` transforms `V.gram` to `D`
(`star P * V.gram.map (algebraMap E R) * P = D`), the Gram pairing in `R` becomes the `D`-pairing
in inverse-frame coordinates `P⁻¹ *ᵥ (algebraMap E R ∘ ·)`. -/
theorem algebraMap_star_dotProduct_gram_mulVec_of_star_mul {R : Type*} [CommRing R] [StarRing R]
    [Algebra E R] [StarModule E R] {P : GL ι R} {D : Matrix ι ι R}
    (hPD : star (P : Matrix ι ι R) * V.gram.map (algebraMap E R) * (P : Matrix ι ι R) = D)
    (x y : ι → E) :
    let f := algebraMap E R
    let u (z : ι → E) := (↑P⁻¹ : Matrix ι ι R) *ᵥ (f ∘ z)
    f (star x ⬝ᵥ V.gram *ᵥ y) = star (u x) ⬝ᵥ D *ᵥ u y := by
  intro f u
  have hcoord (z : ι → E) : (P : Matrix ι ι R) *ᵥ u z = f ∘ z :=
    GeneralLinearGroup.mulVec_inv_mulVec P (f ∘ z)
  have hstar : f ∘ star x = star (f ∘ x) := funext fun i ↦ algebraMap_star_comm (x i)
  rw [f.map_dotProduct_mulVec V.gram (star x) y, hstar, ← hcoord x, ← hcoord y,
    ← star_dotProduct_conjTranspose_mul_mul_mulVec, ← star_eq_conjTranspose, hPD]

/-- In the infinite adeles, the rational Gram pairing is the signed diagonal pairing in
inverse-frame coordinates. -/
theorem algebraMap_star_dotProduct_gram_mulVec (x y : ι → E) :
    let f := algebraMap E (InfiniteAdeleRing E)
    let u (z : ι → E) := (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (f ∘ z)
    f (star x ⬝ᵥ V.gram *ᵥ y) =
      star (u x) ⬝ᵥ (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ u y :=
  V.algebraMap_star_dotProduct_gram_mulVec_of_star_mul V.star_mul_gram_mul_fst x y

/-- In the finite adeles, the rational Gram pairing is the standard dot product in inverse-frame
coordinates. -/
theorem algebraMap_finiteAdele_star_dotProduct_gram_mulVec (x y : ι → E) :
    let f := algebraMap E 𝔸ᶠ[E]
    let u (z : ι → E) := (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (f ∘ z)
    f (star x ⬝ᵥ V.gram *ᵥ y) = star (u x) ⬝ᵥ u y := by
  simpa only [one_mulVec] using
    V.algebraMap_star_dotProduct_gram_mulVec_of_star_mul V.star_mul_gram_mul_snd x y

/-- Over any star `E`-algebra `R` in which an invertible matrix `P` transforms `V.gram` to `D`
(`star P * V.gram.map (algebraMap E R) * P = D`), `P` reads the form `J` as `D`:
`(P⁻¹ u)* D (P⁻¹ v) = u* J v` for matrices `u`, `v` over `E`. -/
theorem conjTranspose_inv_mul_mul_of_star_mul {R : Type*} [CommRing R] [StarRing R] [Algebra E R]
    [StarModule E R] {P : GL ι R} {D : Matrix ι ι R}
    (hPD : star (P : Matrix ι ι R) * V.gram.map (algebraMap E R) * (P : Matrix ι ι R) = D)
    {m : Type*} (u v : Matrix ι m E) :
    ((P : Matrix ι ι R)⁻¹ * u.map (algebraMap E R))ᴴ * D *
        ((P : Matrix ι ι R)⁻¹ * v.map (algebraMap E R)) =
      (uᴴ * V.gram * v).map (algebraMap E R) := by
  have hdet : IsUnit (P : Matrix ι ι R).det := isUnits_det_units P
  rw [← hPD, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv]
  simp only [Matrix.mul_assoc]
  rw [nonsing_inv_mul_cancel_left _ _ (det_conjTranspose (P : Matrix ι ι R) ▸ hdet.star),
    mul_nonsing_inv_cancel_left _ _ hdet]
  simp only [Matrix.map_mul, conjTranspose_map _ fun x ↦ algebraMap_star_comm x]

/-- The Hermitian dual over the ring of integers of an `𝓞 E`-submodule `L` of `E^n`, with respect
to the Gram pairing: the vectors whose pairings with all of `L` are integral. -/
def gramDual (L : Submodule (𝓞 E) (ι → E)) : Submodule (𝓞 E) (ι → E) :=
  V.gramForm.dualSubmodule complexConj_algebraMap_mem_one L

theorem gramDual_def (L : Submodule (𝓞 E) (ι → E)) :
    V.gramDual L = V.gramForm.dualSubmodule complexConj_algebraMap_mem_one L :=
  (rfl)

/-- Membership of the Hermitian dual is integrality of all Gram pairings against the lattice. -/
@[simp] theorem mem_gramDual_iff (L : Submodule (𝓞 E) (ι → E)) (x : ι → E) :
    x ∈ V.gramDual L ↔ ∀ y ∈ L, V.gramForm x y ∈ (algebraMap (𝓞 E) E).range := by
  simp only [RingHom.mem_range, ← Submodule.mem_one]
  exact LinearMap.mem_dualSubmodule

/-- Read in `ℂ` at an infinite place `w`, the archimedean frame equation is
`x_w* J_w x_w = diag(s)`, for the image `J_w` of `J` under the embedding of `w`. -/
theorem map_star_mul_gram_mul_fst (w : InfinitePlace E) :
    star ((V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)).map (infiniteAdeleToComplex E w)) *
        V.gram.map w.embedding *
        (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)).map (infiniteAdeleToComplex E w) =
      diagonal fun i ↦ ((s i : ℤ) : ℂ) := by
  have h := congrArg (Matrix.map · (infiniteAdeleToComplex E w)) V.star_mul_gram_mul_fst
  simpa only [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp,
    infiniteAdeleToComplex_comp_algebraMap, Matrix.map_star_infiniteAdeleToComplex,
    diagonal_map (map_zero _), map_intCast] using h

/-- Read in `ℂ` through the embedding `Φ_w` of a CM type `Φ` above an infinite place `w`, the
archimedean frame equation is `x_w* J_w x_w = diag(s)`, for the image `J_w` of `J` under `Φ_w`. -/
theorem map_star_mul_gram_mul_fst_cmType (Φ : CMType E) (w : InfinitePlace E) :
    star ((V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w)) *
        V.gram.map (Φ.embedding w) *
        (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w) =
      diagonal fun i ↦ ((s i : ℤ) : ℂ) := by
  have h := congrArg (Matrix.map · (Φ.infiniteAdeleToComplex w)) V.star_mul_gram_mul_fst
  simpa only [Matrix.map_mul, Matrix.map_map, Function.comp_def,
    Φ.infiniteAdeleToComplex_algebraMap, star_eq_conjTranspose,
    conjTranspose_map _ (Φ.infiniteAdeleToComplex_star w), diagonal_map (map_zero _),
    map_intCast] using h

/-- **The Gram matrix of a definite frame is positive definite at every complex embedding**: at
the infinite place `w` of `φ`, the frame conjugates the image of `J` to `1_n`, and the conjugate
embedding of `w` transposes the Hermitian matrix. -/
theorem posDef_map_gram (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (φ : E →+* ℂ) :
    (V.gram.map φ).PosDef := by
  let w := InfinitePlace.mk φ
  let A := (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E))
  have heq : star (A.map (infiniteAdeleToComplex E w)) * V.gram.map w.embedding *
      A.map (infiniteAdeleToComplex E w) = 1 := by
    simpa only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one] using
      V.map_star_mul_gram_mul_fst w
  have hpos : (V.gram.map w.embedding).PosDef := by
    apply (V.frame.1.isUnit.map
      (infiniteAdeleToComplex E w).mapMatrix).posDef_star_left_conjugate_iff.mp
    simpa only [RingHom.mapMatrix_apply, A, heq] using (Matrix.PosDef.one :
      (1 : Matrix ι ι ℂ).PosDef)
  -- The conjugate embedding transposes the Hermitian matrix, preserving positivity.
  rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding w) with h | h
  · exact h ▸ hpos
  · rw [← h]
    convert hpos.transpose using 1
    ext i j
    simpa only [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      ComplexEmbedding.conjugate, RingHom.star_apply] using
        congrFun (congrFun hpos.isHermitian.eq j) i

/-! ### Rational points -/

/-- The pair `γ ↦ (x_∞⁻¹ γ x_∞, x_f⁻¹ γ x_f)` of the conjugations of `U(J)(E⁺)`, read diagonally in
`GL_n(E_∞)` and in `GL_n(𝔸_f)`, by the two components of the frame. -/
private def rationalEmbeddingGL :
    unitaryGroupOf V.gram →* GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E] :=
  ((MulAut.conj V.frame.1)⁻¹.toMonoidHom.comp
      ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E))).comp
        (unitaryGroupOf V.gram).subtype)).prod
    ((MulAut.conj V.frame.2)⁻¹.toMonoidHom.comp
      ((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])).comp (unitaryGroupOf V.gram).subtype))

private theorem rationalEmbeddingGL_apply (γ : unitaryGroupOf V.gram) :
    V.rationalEmbeddingGL γ =
      (V.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) γ * V.frame.1,
        V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) γ * V.frame.2) := by
  simp only [rationalEmbeddingGL, MonoidHom.prod_apply, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, Function.comp_apply, MulAut.conj_inv_apply]

/-- The **rational embedding** `γ ↦ x⁻¹ γ x` of the group `U(J)(E⁺) = {γ ∈ GL_n(E) : γ* J γ = J}`
of rational points of the unitary group of the Gram matrix in the adelic unitary group `G(s)`,
`γ` being read diagonally in `GL_n(𝔸)`: the pair of the conjugations by the two components of the
frame, which carry `U(J)` into `G_∞(s)` and into `G_f` as the frame pulls `J` back to `diag(s)`
and to `1_n`. -/
def rationalEmbedding : unitaryGroupOf V.gram →* adelicUnitaryGroup E s :=
  V.rationalEmbeddingGL.codRestrict _ fun γ ↦ by
    rw [rationalEmbeddingGL_apply]
    exact ⟨inv_mul_mul_mem_unitaryGroupOf V.star_mul_gram_mul_fst
        (map_mem_unitaryGroupOf (fun x ↦ algebraMap_star_comm x) γ.property),
      unitaryGroupOf_one.le (inv_mul_mul_mem_unitaryGroupOf V.star_mul_gram_mul_snd
        (map_mem_unitaryGroupOf (fun x ↦ algebraMap_star_comm x) γ.property))⟩

/-- The rational embedding is `γ ↦ x⁻¹ γ x`. -/
@[simp]
theorem coe_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    (V.rationalEmbedding γ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
      (V.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) γ * V.frame.1,
        V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) γ * V.frame.2) :=
  V.rationalEmbeddingGL_apply γ

/-- The **archimedean rational embedding** `γ ↦ x_∞⁻¹ γ x_∞` of `U(J)(E⁺)` in `G_∞(s)`: the
archimedean component of the rational embedding. -/
def infiniteRationalEmbedding : unitaryGroupOf V.gram →* infiniteAdelicUnitaryGroup E s :=
  (adelicUnitaryGroup.infinitePart E s).comp V.rationalEmbedding

/-- The archimedean component of the rational embedding is the archimedean rational embedding. -/
@[simp]
theorem infinitePart_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    adelicUnitaryGroup.infinitePart E s (V.rationalEmbedding γ) = V.infiniteRationalEmbedding γ :=
  (rfl)

/-- The archimedean rational embedding is `γ ↦ x_∞⁻¹ γ x_∞`. -/
@[simp]
theorem coe_infiniteRationalEmbedding (γ : unitaryGroupOf V.gram) :
    (V.infiniteRationalEmbedding γ : GL ι (InfiniteAdeleRing E)) =
      V.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) γ * V.frame.1 := by
  rw [← infinitePart_rationalEmbedding, adelicUnitaryGroup.coe_infinitePart,
    coe_rationalEmbedding]

/-- The component at an infinite place `v`, read through a CM type `Φ`, of a rational point `γ`
embedded in `G_∞(s)`, is the conjugate `x_v⁻¹ γ x_v` of `γ`, read over `ℂ` via `Φ.embedding v`,
by the component `x_v` of the archimedean frame. -/
theorem unitaryAt_infiniteRationalEmbedding (Φ : CMType E) (v : InfinitePlace E)
    (γ : unitaryGroupOf V.gram) :
    (Φ.unitaryAt v s (V.infiniteRationalEmbedding γ) : GL ι ℂ) =
      (GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1)⁻¹ *
        GeneralLinearGroup.map (Φ.embedding v) (γ : GL ι E) *
        GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1 := by
  have hcomp : (Φ.infiniteAdeleToComplex v).comp (algebraMap E (InfiniteAdeleRing E)) =
      Φ.embedding v := RingHom.ext (Φ.infiniteAdeleToComplex_algebraMap v)
  apply Units.ext
  rw [Φ.coe_unitaryAt, coe_infiniteRationalEmbedding, ← GeneralLinearGroup.val_map_apply,
    map_mul, map_mul, map_inv, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    hcomp]

/-- The **finite rational embedding** `γ ↦ x_f⁻¹ γ x_f` of `U(J)(E⁺)` in `G_f`: the finite
component of the rational embedding. Its image is `Γ_{V,f}` (`finiteRationalPoints_def`). -/
def finiteRationalEmbedding : unitaryGroupOf V.gram →* finiteAdelicUnitaryGroup E ι :=
  (adelicUnitaryGroup.finitePart E s).comp V.rationalEmbedding

/-- The finite component of the rational embedding is the finite rational embedding. -/
@[simp]
theorem finitePart_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    adelicUnitaryGroup.finitePart E s (V.rationalEmbedding γ) = V.finiteRationalEmbedding γ :=
  (rfl)

/-- The finite rational embedding is `γ ↦ x_f⁻¹ γ x_f`. -/
@[simp]
theorem coe_finiteRationalEmbedding (γ : unitaryGroupOf V.gram) :
    (V.finiteRationalEmbedding γ : GL ι 𝔸ᶠ[E]) =
      V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) γ * V.frame.2 := by
  rw [← finitePart_rationalEmbedding, adelicUnitaryGroup.coe_finitePart, coe_rationalEmbedding]

/-- The component at a finite place `w` of a rational point `γ`, embedded in `G_f`, is the conjugate
`x_w⁻¹ γ x_w` of `γ`, read over `E_w`, by the component `x_w` of the frame. -/
theorem proj_finiteRationalEmbedding (w : HeightOneSpectrum (𝓞 E)) (γ : unitaryGroupOf V.gram) :
    finiteAdelicUnitaryGroup.proj E ι w (V.finiteRationalEmbedding γ) =
      (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
          V.frame.2)⁻¹ *
        GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) (γ : GL ι E) *
        GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
          V.frame.2 := by
  let f : 𝔸ᶠ[E] →+* w.adicCompletion E := FiniteAdeleRing.proj E w
  have hcomp : f.comp (algebraMap E 𝔸ᶠ[E]) = algebraMap E (w.adicCompletion E) :=
    RingHom.ext (FiniteAdeleRing.proj E w).commutes
  have he := finiteAdelicUnitaryGroup.proj_eq_map w (V.finiteRationalEmbedding γ)
  rw [coe_finiteRationalEmbedding] at he
  rw [he, ← map_inv]
  simp only [map_mul, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp]
  rw [hcomp]

/-- The finite component of the rational embedding is already injective. -/
theorem finiteRationalEmbedding_injective : Function.Injective V.finiteRationalEmbedding := by
  intro γ δ h
  have h' := congrArg (fun u : finiteAdelicUnitaryGroup E ι ↦ (u : GL ι 𝔸ᶠ[E])) h
  simp only [coe_finiteRationalEmbedding, mul_left_inj, mul_right_inj] at h'
  exact Subtype.ext (GeneralLinearGroup.map_injective
    (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E)) h')

/-- The rational embedding is injective. -/
theorem rationalEmbedding_injective : Function.Injective V.rationalEmbedding := by
  intro γ δ h
  apply V.finiteRationalEmbedding_injective
  simpa only [finitePart_rationalEmbedding] using congrArg (adelicUnitaryGroup.finitePart E s) h

/-- The **rational points** `Γ_V` of a space with an adelic frame: the image of `U(J)(E⁺)` in the
adelic unitary group `G(s)` under the rational embedding `γ ↦ x⁻¹ γ x`. -/
def rationalPoints : Subgroup (adelicUnitaryGroup E s) :=
  V.rationalEmbedding.range

/-- The rational points `Γ_V` are the range of the rational embedding; with
`MonoidHom.mem_range`, this describes membership in `Γ_V`. -/
theorem rationalPoints_def : V.rationalPoints = V.rationalEmbedding.range :=
  (rfl)

/-- The rational embedding takes values in the rational points. -/
@[simp]
theorem rationalEmbedding_mem_rationalPoints (γ : unitaryGroupOf V.gram) :
    V.rationalEmbedding γ ∈ V.rationalPoints :=
  ⟨γ, rfl⟩

/-- The group isomorphism `U(J)(E⁺) ≃* Γ_V` induced by the injective rational embedding
`γ ↦ x⁻¹ γ x`. -/
def rationalPointsEquiv : unitaryGroupOf V.gram ≃* V.rationalPoints :=
  (MonoidHom.ofInjective V.rationalEmbedding_injective).trans
    (MulEquiv.subgroupCongr V.rationalPoints_def.symm)

/-- `rationalPointsEquiv` acts by the rational embedding. -/
@[simp]
theorem coe_rationalPointsEquiv (γ : unitaryGroupOf V.gram) :
    (V.rationalPointsEquiv γ : adelicUnitaryGroup E s) = V.rationalEmbedding γ :=
  MonoidHom.ofInjective_apply V.rationalEmbedding_injective

/-- `rationalPointsEquiv.symm` is a right inverse to `rationalEmbedding` on `Γ_V`: re-embedding
the preimage recovers the rational point. -/
@[simp]
theorem rationalEmbedding_rationalPointsEquiv_symm (γ : V.rationalPoints) :
    V.rationalEmbedding (V.rationalPointsEquiv.symm γ) = ↑γ := by
  rw [← V.coe_rationalPointsEquiv, MulEquiv.apply_symm_apply]

/-- The **finite rational points** `Γ_{V,f}` of a space with an adelic frame: the image in the
finite adelic unitary group `G_f` of `U(J)(E⁺)` under the finite rational embedding
`γ ↦ x_f⁻¹ γ x_f`, that is the image of the rational points `Γ_V` in `G_f`
(`finiteRationalPoints_eq_map`). -/
def finiteRationalPoints : Subgroup (finiteAdelicUnitaryGroup E ι) :=
  V.finiteRationalEmbedding.range

/-- The finite rational points `Γ_{V,f}` are the range of the finite rational embedding. -/
theorem finiteRationalPoints_def : V.finiteRationalPoints = V.finiteRationalEmbedding.range :=
  (rfl)

/-- `Γ_{V,f}` is the image of the rational points `Γ_V` in `G_f`. -/
theorem finiteRationalPoints_eq_map :
    V.finiteRationalPoints = V.rationalPoints.map (adelicUnitaryGroup.finitePart E s) := by
  rw [finiteRationalPoints_def, rationalPoints_def, ← MonoidHom.range_comp]
  exact congrArg MonoidHom.range (MonoidHom.ext fun γ ↦ (V.finitePart_rationalEmbedding γ).symm)

/-- The bijection `Γ_V ≃ Γ_{V,f}`, `γ ↦ γ_f`: both are images of `U(J)(E⁺)` under injective
embeddings. -/
def rationalPointsEquivFinite : V.rationalPoints ≃* V.finiteRationalPoints :=
  V.rationalPointsEquiv.symm.trans <|
    (MonoidHom.ofInjective V.finiteRationalEmbedding_injective).trans
      (MulEquiv.subgroupCongr V.finiteRationalPoints_def).symm

/-- `rationalPointsEquivFinite` is the finite component. -/
@[simp]
theorem coe_rationalPointsEquivFinite (γ : V.rationalPoints) :
    (V.rationalPointsEquivFinite γ : finiteAdelicUnitaryGroup E ι) =
      adelicUnitaryGroup.finitePart E s γ := by
  obtain ⟨δ, rfl⟩ := V.rationalPointsEquiv.surjective γ
  simp [rationalPointsEquivFinite, MonoidHom.ofInjective_apply]

/-- `Γ_{V,f}` consists of the conjugates `x_f⁻¹ γ x_f` of the elements `γ ∈ U(J)(E⁺)` by the
finite component `x_f` of the frame. -/
theorem mem_finiteRationalPoints_iff {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ V.finiteRationalPoints ↔ ∃ γ : unitaryGroupOf V.gram,
      V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) γ * V.frame.2 =
        (g : GL ι 𝔸ᶠ[E]) := by
  simp only [finiteRationalPoints_def, MonoidHom.mem_range, Subtype.ext_iff,
    coe_finiteRationalEmbedding]

/-- **Rational isometries in terms of frames, over any extension.** Let `R` be an `E`-algebra with
involution and `E → R` injective, and let `P` and `P'` be invertible matrices over `R` that pull the
forms of `V = (J, x)` and `V' = (J', x')` back to the same `D`: `P* J P = D` and `P'* J' P' = D`. A
rational matrix `z` satisfies `z* J z = J'` exactly when `P⁻¹ z P'` is an isometry of `D`. -/
theorem inv_mul_map_mul_mem_unitaryGroupOf_iff {s' : ι → ℤˣ} (V' : FramedHermitianSpace E s')
    {R : Type*} [CommRing R] [StarRing R] [Algebra E R] [StarModule E R]
    (h_inj : Function.Injective (algebraMap E R)) {P P' : GL ι R} {D : Matrix ι ι R}
    (hP : star (P : Matrix ι ι R) * V.gram.map (algebraMap E R) * P = D)
    (hP' : star (P' : Matrix ι ι R) * V'.gram.map (algebraMap E R) * P' = D) {z : GL ι E} :
    P⁻¹ * GeneralLinearGroup.map (algebraMap E R) z * P' ∈ unitaryGroupOf D ↔
      star (z : Matrix ι ι E) * V.gram * z = V'.gram := by
  -- With `u = P⁻¹ z P'`, `u* D u = P'* (z* J z) P'`.
  have h_star : star ((P⁻¹ * GeneralLinearGroup.map (algebraMap E R) z * P' : GL ι R) :
        Matrix ι ι R) * D * (P⁻¹ * GeneralLinearGroup.map (algebraMap E R) z * P' : GL ι R) =
      star (P' : Matrix ι ι R) *
        (star (z : Matrix ι ι E) * V.gram * z).map (algebraMap E R) * P' := by
    have h := V.conjTranspose_inv_mul_mul_of_star_mul hP (z : Matrix ι ι E) z
    rw [← star_eq_conjTranspose, ← Matrix.coe_units_inv] at h
    rw [star_eq_conjTranspose (z : Matrix ι ι E), ← h]
    simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, star_mul, mul_assoc]
  rw [mem_unitaryGroupOf_iff, h_star]
  refine ⟨fun h ↦ Matrix.map_injective h_inj ?_, fun h ↦ h ▸ hP'⟩
  exact P'.isUnit.star.mul_left_cancel (P'.isUnit.mul_right_cancel (h.trans hP'.symm))

/-- **Rational isometries in terms of infinite frames.** Let `x_∞` and `x'_∞` be the infinite frames
of `V = (J, x)` and `W = (J', x')`, two spaces of the same signs `s`. A rational matrix `z`
satisfies `z* J z = J'` exactly when `x_∞⁻¹ z x'_∞` lies in `G_∞(s)`. -/
theorem inv_frame_fst_mul_map_mul_frame_fst_mem_iff (W : FramedHermitianSpace E s) {z : GL ι E} :
    V.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) z * W.frame.1 ∈
        infiniteAdelicUnitaryGroup E s ↔
      star (z : Matrix ι ι E) * V.gram * z = W.gram :=
  V.inv_mul_map_mul_mem_unitaryGroupOf_iff W (algebraMap E (InfiniteAdeleRing E)).injective
    V.star_mul_gram_mul_fst W.star_mul_gram_mul_fst

/-- **Rational isometries in terms of finite frames.** Let `x_f` and `x'_f` be the finite frames of
`V = (J, x)` and `V' = (J', x')`. A rational matrix `z` satisfies `z* J z = J'` exactly when
`x_f⁻¹ z x'_f` lies in the finite adelic unitary group `G_f`. -/
theorem inv_frame_snd_mul_map_mul_frame_snd_mem_iff {s' : ι → ℤˣ}
    (V' : FramedHermitianSpace E s') {z : GL ι E} :
    V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * V'.frame.2 ∈
        finiteAdelicUnitaryGroup E ι ↔
      star (z : Matrix ι ι E) * V.gram * z = V'.gram := by
  rw [finiteAdelicUnitaryGroup, ← unitaryGroupOf_one]
  exact V.inv_mul_map_mul_mem_unitaryGroupOf_iff V'
    (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E))
    V.star_mul_gram_mul_snd V'.star_mul_gram_mul_snd

/-- **Rational isometries become conjugations.** Let `V = (J, x)` and `W = (J', x')` have the same
signs, and let `z* J z = J'` for some `z ∈ GL_n(E)`. There is `g ∈ G(s)` such that the rational
embeddings of `γ ∈ U(J)` and `δ ∈ U(J')` with `γ = z δ z⁻¹` are conjugate by `g`. -/
theorem exists_rationalEmbedding_eq_conj (W : FramedHermitianSpace E s) {z : GL ι E}
    (hz : star (z : Matrix ι ι E) * V.gram * z = W.gram) :
    ∃ g : adelicUnitaryGroup E s, ∀ (γ : unitaryGroupOf V.gram) (δ : unitaryGroupOf W.gram),
      z * δ * z⁻¹ = (γ : GL ι E) →
        V.rationalEmbedding γ = g * W.rationalEmbedding δ * g⁻¹ := by
  refine ⟨⟨(_, _), (V.inv_frame_fst_mul_map_mul_frame_fst_mem_iff W).2 hz,
    (V.inv_frame_snd_mul_map_mul_frame_snd_mem_iff W).2 hz⟩, fun γ δ h ↦ Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coe_rationalEmbedding,
    coe_rationalEmbedding, ← h]
  simp only [map_mul, map_inv, Prod.mk_mul_mk, Prod.inv_mk, Prod.mk.injEq]
  constructor <;> group

/-- The projection at any single finite place is faithful on the rational points of a framed
Hermitian space. -/
theorem injOn_proj_finiteRationalPoints (V : FramedHermitianSpace E s)
    (w : HeightOneSpectrum (𝓞 E)) :
    Set.InjOn (finiteAdelicUnitaryGroup.proj E ι w) V.finiteRationalPoints := by
  intro a ha b hb hab
  rw [V.finiteRationalPoints_def] at ha hb
  obtain ⟨γ, rfl⟩ := ha
  obtain ⟨δ, rfl⟩ := hb
  rw [V.proj_finiteRationalEmbedding, V.proj_finiteRationalEmbedding] at hab
  have hγδ : (γ : GL ι E) = δ :=
    GeneralLinearGroup.map_injective (algebraMap E (w.adicCompletion E)).injective
      (mul_left_cancel (mul_right_cancel hab))
  exact congrArg V.finiteRationalEmbedding (Subtype.ext hγδ)

/-! ### The lattice -/

/-- The **lattice** `Λ_V = {y ∈ E^n : (x⁻¹ y)_f ∈ Ô^n}` of a space with an adelic frame: the vectors
of `E^n`, read diagonally in `𝔸_f^n`, that the inverse of the finite component of the frame
carries to integral vectors. It is the preimage of the `𝓞_E`-submodule `Ô^n` of `𝔸_f^n` under the
`𝓞_E`-linear map `y ↦ x_f⁻¹ y`, so an `𝓞_E`-submodule of `E^n`. -/
def lattice : Submodule (𝓞 E) (ι → E) :=
  (Submodule.pi Set.univ fun _ : ι ↦ (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubmodule).comap
    ((mulVecLin (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E])).restrictScalars (𝓞 E) ∘ₗ
      ((Algebra.linearMap E 𝔸ᶠ[E]).compLeft ι).restrictScalars (𝓞 E))

/-- `y ∈ Λ_V` exactly when `(x⁻¹ y)_f` is integral. -/
theorem mem_lattice_iff {y : ι → E} :
    y ∈ V.lattice ↔ ∀ i, ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y)) i ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [lattice, Submodule.mem_comap]
  refine Submodule.mem_pi.trans (forall_congr' fun i ↦ ?_)
  simp only [Set.mem_univ, true_implies, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply]
  -- What remains is `(Algebra.linearMap E 𝔸_f).compLeft ι y = algebraMap E 𝔸_f ∘ y` and
  -- `Subalgebra.mem_toSubmodule`, true by definition. Neither `rw` nor `simp` applies them: `Ô` is
  -- a submodule for the `𝓞 E`-module structure `FiniteAdeleRing.instAlgebra_1` of `𝔸_f`, while
  -- instance synthesis gives the linear map the structure `RingOfIntegers.instAlgebra E` through
  -- `E`, which agrees with it only up to unfolding.
  exact Iff.rfl

/-- If the finite frame of `V` is `B k` with `k ∈ GL_n(Ô)`, the lattice of `V` consists of the
vectors whose coordinates in `B` are integral finite adeles. -/
theorem mem_lattice_iff_of_frame_snd_eq_mul {B : Matrix ι ι 𝔸ᶠ[E]} {k : GL ι 𝔸ᶠ[E]}
    (hk : k ∈ (FiniteAdeleRing.integralGL E ι).range)
    (h : (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) = B * k) {y : ι → E} :
    y ∈ V.lattice ↔ ∀ i, (B⁻¹ *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y)) i ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E :=
  V.mem_lattice_iff.trans
    (FiniteAdeleRing.forall_inv_mulVec_mem_integralAdeles_iff_of_eq_mul hk h)

/-- The columns of a matrix `Y` over `E` belong to the point lattice precisely when applying the
inverse finite frame to `Y` yields a matrix of integral finite adeles. -/
theorem forall_col_mem_lattice_iff {κ : Type*} (Y : Matrix ι κ E) :
    (∀ j, Y.col j ∈ V.lattice) ↔
    (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * Y.map (algebraMap E 𝔸ᶠ[E]) ∈
      (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]).matrix := by
  simp only [mem_lattice_iff, Set.mem_matrix, SetLike.mem_coe, ← col_apply (_ * _) _ _,
    col_mul_eq_mulVec_col, col_map]
  exact forall_comm

/-! ### Frame coordinates -/

/-- The **frame coordinates** `u ↦ x u` of `𝔸^ι = E_∞^ι × 𝔸_f^ι`, read in `𝔸[E]^ι`: the
coordinate at `i` is the adele `((x_∞ u_∞) i, (x_f u_f) i)`. -/
def frameCoords : ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) ≃ₜ+ (ι → 𝔸[E]) :=
  ContinuousAddEquiv.trans
    { toFun u := ((↑V.frame.1 : Matrix ι ι _) *ᵥ u.1, (↑V.frame.2 : Matrix ι ι _) *ᵥ u.2)
      invFun u := ((↑V.frame.1⁻¹ : Matrix ι ι _) *ᵥ u.1, (↑V.frame.2⁻¹ : Matrix ι ι _) *ᵥ u.2)
      left_inv u := by simp [mulVec_mulVec]
      right_inv u := by simp [mulVec_mulVec]
      map_add' u v := by simp [mulVec_add]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    (adelicVectorEquiv (𝓞 E) E ι)

/-- The frame coordinates of `u` at `i` are the adele `((x_∞ u_∞) i, (x_f u_f) i)`. -/
@[simp]
theorem frameCoords_apply (u : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) (i : ι) :
    V.frameCoords u i =
      (((↑V.frame.1 : Matrix ι ι _) *ᵥ u.1) i, ((↑V.frame.2 : Matrix ι ι _) *ᵥ u.2) i) :=
  adelicVectorEquiv_apply _ i

/-- The adelic vector with frame coordinates `w` is `(x_∞⁻¹ w_∞, x_f⁻¹ w_f)`. -/
@[simp]
theorem frameCoords_symm_apply (w : ι → 𝔸[E]) :
    V.frameCoords.symm w = ((↑V.frame.1⁻¹ : Matrix ι ι _) *ᵥ fun i ↦ (w i).1,
      (↑V.frame.2⁻¹ : Matrix ι ι _) *ᵥ fun i ↦ (w i).2) :=
  V.frameCoords.injective <| by
    rw [ContinuousAddEquiv.apply_symm_apply]
    funext i
    simp [mulVec_mulVec]

/-! ### Rational coordinates -/

/-- The **rational coordinates** `g ↦ x g x⁻¹` of `G(s)`, at the infinite and at the finite
places: the conjugation by the frame, read in the matrix rings, a monoid homomorphism. -/
def rationalCoords :
    adelicUnitaryGroup E s →* Matrix ι ι (InfiniteAdeleRing E) × Matrix ι ι 𝔸ᶠ[E] :=
  ((Units.coeHom _).prodMap (Units.coeHom _)).comp
    ((MulAut.conj V.frame).toMonoidHom.comp (adelicUnitaryGroup E s).subtype)

/-- The rational coordinates of `g` at the infinite places are `x_∞ g_∞ x_∞⁻¹`. -/
theorem rationalCoords_fst (g : adelicUnitaryGroup E s) :
    (V.rationalCoords g).1 = (V.frame.1 : Matrix ι ι _) *
      ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι _) *
        (V.frame.1 : Matrix ι ι _)⁻¹ := by
  simp [rationalCoords, MulAut.conj_apply, coe_units_inv]

/-- The rational coordinates of `g` at the finite places are `x_f g_f x_f⁻¹`. -/
theorem rationalCoords_snd (g : adelicUnitaryGroup E s) :
    (V.rationalCoords g).2 = (V.frame.2 : Matrix ι ι _) *
      ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι _) *
        (V.frame.2 : Matrix ι ι _)⁻¹ := by
  simp [rationalCoords, MulAut.conj_apply, coe_units_inv]

/-- At the infinite places, the rational coordinates of `g⁻¹` are the inverse matrix of those of
`g`. -/
@[simp]
theorem rationalCoords_inv_fst (g : adelicUnitaryGroup E s) :
    (V.rationalCoords g⁻¹).1 = (V.rationalCoords g).1⁻¹ := by
  simp [rationalCoords_fst, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- At the finite places, the rational coordinates of `g⁻¹` are the inverse matrix of those of
`g`. -/
@[simp]
theorem rationalCoords_inv_snd (g : adelicUnitaryGroup E s) :
    (V.rationalCoords g⁻¹).2 = (V.rationalCoords g).2⁻¹ := by
  simp [rationalCoords_snd, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- The rational coordinates of a rational point `x⁻¹ γ x` are the images of `γ` over the infinite
and the finite adeles. -/
@[simp] theorem rationalCoords_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    V.rationalCoords (V.rationalEmbedding γ) =
      (γ.val.val.map (algebraMap E (InfiniteAdeleRing E)),
        γ.val.val.map (algebraMap E 𝔸ᶠ[E])) := by
  refine Prod.ext ?_ ?_ <;>
  simp [rationalCoords_fst, rationalCoords_snd, ← coe_units_inv, Matrix.mul_assoc]

/-! ### The moved space -/

/-- The right action of the adelic unitary group `G(s)` on the spaces with an adelic frame of
signs `s`: the **moved space** `V · g = (J, x g)`. -/
instance : MulAction (adelicUnitaryGroup E s)ᵐᵒᵖ (FramedHermitianSpace E s) where
  smul g V :=
    { gram := V.gram
      frame := V.frame * g.unop
      -- `x g` pulls `J` back to the forms of `x`, as `g` preserves them.
      star_mul_gram_mul_fst := by
        rw [Prod.fst_mul, Units.val_mul]
        exact star_mul_mul_mul_eq_of_mem_unitaryGroupOf V.star_mul_gram_mul_fst g.unop.property.1
      star_mul_gram_mul_snd := by
        exact V.star_mul_gram_mul_finiteFrame ⟨_, g.unop.property.2⟩ }
  -- Elaborated as tactic blocks, after the proofs in `smul`, so that the frames reduce.
  one_smul V := by exact FramedHermitianSpace.ext rfl (mul_one V.frame)
  mul_smul _ _ _ := by exact FramedHermitianSpace.ext rfl (mul_assoc _ _ _).symm

/-- Moving a space does not change its Gram matrix. -/
@[simp]
theorem gram_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) : (g • V).gram = V.gram :=
  (rfl)

/-- Moving a space does not change its Gram pairing. -/
@[simp]
theorem gramForm_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) : (g • V).gramForm = V.gramForm :=
  LinearMap.ext₂ fun v w ↦ by rw [gramForm_apply, gramForm_apply, gram_smul]

/-- The frame of the moved space `V · g` is `x g`. -/
@[simp]
theorem frame_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) :
    (g • V).frame = V.frame * (g.unop : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) :=
  (rfl)

/-- Moving a space by `(1, g)`, for `g ∈ G_f`, does not change its archimedean frame. -/
theorem frame_smul_ofFinite_fst (g : finiteAdelicUnitaryGroup E ι) :
    (MulOpposite.op (adelicUnitaryGroup.ofFinite E s g) • V).frame.1 = V.frame.1 := by
  simp only [frame_smul, MulOpposite.unop_op, adelicUnitaryGroup.coe_ofFinite, Prod.fst_mul,
    mul_one]

/-- Moving a space by `(1, g)`, for `g ∈ G_f`, multiplies its finite frame by `g` on the right. -/
theorem frame_smul_ofFinite_snd (g : finiteAdelicUnitaryGroup E ι) :
    (MulOpposite.op (adelicUnitaryGroup.ofFinite E s g) • V).frame.2 =
      V.frame.2 * (g : GL ι 𝔸ᶠ[E]) := by
  simp only [frame_smul, MulOpposite.unop_op, adelicUnitaryGroup.coe_ofFinite, Prod.snd_mul]

/-- The rational embedding of the moved space `V · g` is that of `V` followed by conjugation by
`g⁻¹`: `(x g)⁻¹ γ (x g) = g⁻¹ (x⁻¹ γ x) g`. -/
theorem rationalEmbedding_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) (γ : unitaryGroupOf V.gram) :
    (g • V).rationalEmbedding γ = MulAut.conj g.unop⁻¹ (V.rationalEmbedding γ) := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
  simp only [coe_rationalEmbedding, frame_smul, MulAut.conj_apply, inv_inv, Subgroup.coe_mul,
    Subgroup.coe_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, _root_.mul_inv_rev,
    mul_assoc]

/-- The rational embedding of the space `V · x` moved by `x ∈ G(s)` is that of `V` conjugated by
`x`: it sends `γ` to `x⁻¹ (V.rationalEmbedding γ) x`. -/
theorem rationalEmbedding_op_smul (x : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram) :
    (MulOpposite.op x • V).rationalEmbedding γ = x⁻¹ * V.rationalEmbedding γ * x := by
  simpa only [MulOpposite.unop_op, MulAut.conj_apply, inv_inv] using
    V.rationalEmbedding_smul (MulOpposite.op x) γ

/-- **A rational point of a moved space moves the space by a rational point**: moving `V · g` by the
point `γ` embedded in it is moving `V` by `γ g`. -/
theorem op_rationalEmbedding_smul_op_smul (g : adelicUnitaryGroup E s)
    (γ : unitaryGroupOf V.gram) :
    MulOpposite.op ((MulOpposite.op g • V).rationalEmbedding γ) • MulOpposite.op g • V =
      MulOpposite.op (V.rationalEmbedding γ * g) • V := by
  rw [smul_smul, ← MulOpposite.op_mul, rationalEmbedding_op_smul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul]

/-- **Rational points of a moved space**: `Γ_{V·g} = g⁻¹ Γ_V g`. -/
theorem rationalPoints_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) :
    (g • V).rationalPoints = V.rationalPoints.map (MulAut.conj g.unop⁻¹).toMonoidHom := by
  rw [rationalPoints_def, rationalPoints_def, MonoidHom.map_range]
  exact congrArg MonoidHom.range (MonoidHom.ext (V.rationalEmbedding_smul g))

/-- **Finite rational points of a moved space**: `Γ_{V·g, f} = g_f⁻¹ Γ_{V,f} g_f`, for `g_f` the
finite component of `g`. -/
theorem finiteRationalPoints_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) :
    (g • V).finiteRationalPoints = V.finiteRationalPoints.map
      (MulAut.conj (adelicUnitaryGroup.finitePart E s g.unop)⁻¹).toMonoidHom := by
  rw [finiteRationalPoints_eq_map, finiteRationalPoints_eq_map, rationalPoints_smul,
    Subgroup.map_map, Subgroup.map_map]
  -- the finite component of `g⁻¹ h g` is `g_f⁻¹ h_f g_f`
  exact congrArg V.rationalPoints.map (MonoidHom.ext fun h ↦ by simp)

/-- The archimedean frame of the space moved by a rational point is `γ x_∞`: moving `V` by
`x⁻¹ γ x` multiplies its frame by `γ` on the left. -/
theorem frame_smul_rationalEmbedding_fst (γ : unitaryGroupOf V.gram) :
    (MulOpposite.op (V.rationalEmbedding γ) • V).frame.1 =
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) (γ : GL ι E) * V.frame.1 := by
  simp only [frame_smul, MulOpposite.unop_op, coe_rationalEmbedding, Prod.fst_mul, ← mul_assoc,
    mul_inv_cancel, one_mul]

/-- The finite frame of the space moved by a rational point is `γ x_f`. -/
theorem frame_smul_rationalEmbedding_snd (γ : unitaryGroupOf V.gram) :
    (MulOpposite.op (V.rationalEmbedding γ) • V).frame.2 =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E) * V.frame.2 := by
  simp only [frame_smul, MulOpposite.unop_op, coe_rationalEmbedding, Prod.snd_mul, ← mul_assoc,
    mul_inv_cancel, one_mul]

/-- The adelic frame of the moved space `V · g` is `x g`. -/
theorem adelicFrame_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) :
    (g • V).adelicFrame = V.adelicFrame * adelicUnitaryGroup.toAdeleGL E s g.unop := by
  rw [adelicFrame_def, frame_smul, map_mul, adelicFrame_def, adelicUnitaryGroup.toAdeleGL_apply]

/-- The adelic frame conjugates the rational embedding to the diagonal embedding:
`x (x⁻¹ γ x) = γ x`. -/
theorem adelicFrame_mul_toAdeleGL_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    V.adelicFrame * adelicUnitaryGroup.toAdeleGL E s (V.rationalEmbedding γ) =
      GeneralLinearGroup.map (algebraMap E 𝔸[E]) (γ : GL ι E) * V.adelicFrame := by
  -- the diagonal image of `γ` has components the images of `γ`
  have h : GeneralLinearGroup.map (algebraMap E 𝔸[E]) (γ : GL ι E) =
      (prodEquivGL ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm
        (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) (γ : GL ι E),
          GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E)) := by
    ext i j : 2
    exact Prod.ext (by simp) (by simp)
  rw [h, adelicFrame_def, adelicUnitaryGroup.toAdeleGL_apply, ← map_mul, ← map_mul,
    coe_rationalEmbedding]
  congr 1
  ext1 <;> simp [mul_assoc]

/-- A rational point `γ` carries the lattice of `V` onto that of `V·(x⁻¹ γ x)`. -/
@[simp]
theorem mulVec_mem_lattice_smul_rationalEmbedding_iff (γ : unitaryGroupOf V.gram) {y : ι → E} :
    ((γ : GL ι E) : Matrix ι ι E) *ᵥ y ∈ (MulOpposite.op (V.rationalEmbedding γ) • V).lattice ↔
      y ∈ V.lattice := by
  -- `(γ x_f)⁻¹ (γ y) = x_f⁻¹ y`
  have hvec : algebraMap E 𝔸ᶠ[E] ∘ (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) =
      (↑(GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E)) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        (algebraMap E 𝔸ᶠ[E] ∘ y) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  rw [mem_lattice_iff, mem_lattice_iff, hvec, mulVec_mulVec, ← Units.val_mul,
    frame_smul_rationalEmbedding_snd, _root_.mul_inv_rev, inv_mul_cancel_right]


/-- **A common denominator for a compact set of finite components.** For a compact set `S` of
`G(s)` there is a positive integer `N` such that `N y` lies in the lattice of `V` whenever `y`
lies in the lattice of the moved space `V·h`, for every `h ∈ S` and every space `V`. -/
theorem exists_nsmul_mem_lattice_of_mem_lattice_smul {S : Set (adelicUnitaryGroup E s)}
    (hS : IsCompact S) : ∃ N : ℕ, N ≠ 0 ∧ ∀ h ∈ S, ∀ (V : FramedHermitianSpace E s) (y : ι → E),
      y ∈ (MulOpposite.op h • V).lattice → N • y ∈ V.lattice := by
  -- the entries of the finite components of the points of `S` form a compact set
  let T : Set 𝔸ᶠ[E] := ⋃ i, ⋃ j, (fun h : adelicUnitaryGroup E s ↦
    ((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]) i j) '' S
  have hfin : Continuous fun h : adelicUnitaryGroup E s ↦
      ((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)
  have hT : IsCompact T := isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦
    hS.image ((continuous_apply j).comp ((continuous_apply i).comp hfin))
  obtain ⟨N, hN0, hNT⟩ :=
    NumberField.FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles_of_isCompact hT
  refine ⟨N, hN0, ?_⟩
  intro h hh V y hy
  set g := (h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2
  have hN (i j : ι) : (N : 𝔸ᶠ[E]) * (g : Matrix ι ι 𝔸ᶠ[E]) i j ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    hNT _ (Set.mem_iUnion₂.2 ⟨i, j, h, hh, rfl⟩)
  -- `x_f⁻¹ (N y) = (N h_f) ((x h)_f⁻¹ y)`
  have hframe : (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) =
      (↑g : Matrix ι ι 𝔸ᶠ[E]) * (↑(MulOpposite.op h • V).frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) := by
    rw [frame_smul, MulOpposite.unop_op, Prod.snd_mul, _root_.mul_inv_rev, ← Units.val_mul,
      mul_inv_cancel_left]
  have hcomp : algebraMap E 𝔸ᶠ[E] ∘ (N • y) = (N : 𝔸ᶠ[E]) • (algebraMap E 𝔸ᶠ[E] ∘ y) := by
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply, nsmul_eq_mul,
      map_mul, map_natCast, smul_eq_mul]
  rw [mem_lattice_iff] at hy ⊢
  intro i
  rw [hcomp, mulVec_smul, hframe, ← mulVec_mulVec, Pi.smul_apply, mulVec_apply_eq_sum,
    smul_eq_mul, Finset.mul_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [← mul_assoc]
  exact mul_mem (hN i j) (hy j)

/-- **A common denominator for rational points with finite part in a compact set.** For a compact
set `Ω` of `G_f` there is a positive integer `N` such that, for every space `V`, every
`x ∈ G(s)` and every rational point `γ` with `(x⁻¹ γ x)_f ∈ Ω`, the vector `N (γ y)` lies in the
lattice of the moved space `V · x` whenever `y` does. -/
theorem exists_nsmul_mulVec_mem_lattice_smul {Ω : Set (finiteAdelicUnitaryGroup E ι)}
    (hΩ : IsCompact Ω) : ∃ N : ℕ, N ≠ 0 ∧ ∀ (V : FramedHermitianSpace E s)
      (x : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram) (y : ι → E),
      adelicUnitaryGroup.finitePart E s (x⁻¹ * V.rationalEmbedding γ * x) ∈ Ω →
      y ∈ (MulOpposite.op x • V).lattice →
      N • (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) ∈ (MulOpposite.op x • V).lattice := by
  obtain ⟨N, hN0, hN⟩ := exists_nsmul_mem_lattice_of_mem_lattice_smul
    (hΩ.image (adelicUnitaryGroup.continuous_ofFinite s))
  refine ⟨N, hN0, fun V x γ y hγ hy ↦ hN _ ⟨_, hγ, rfl⟩ _ _ ?_⟩
  -- the lattice of `(V · x) · (x⁻¹ γ x)` only depends on the finite component of `x⁻¹ γ x`
  simpa only [rationalEmbedding_op_smul, mem_lattice_iff, frame_smul, MulOpposite.unop_op,
    Prod.snd_mul, adelicUnitaryGroup.coe_ofFinite, adelicUnitaryGroup.coe_finitePart] using
    ((MulOpposite.op x • V).mulVec_mem_lattice_smul_rationalEmbedding_iff γ).2 hy


/-- Moving a space by an element of `G(s)` whose finite component lies in
`K₀ = G_f ∩ GL_n(Ô)` does not change its lattice. -/
theorem lattice_smul_of_mem_integralAdelicUnitaryGroup (g : (adelicUnitaryGroup E s)ᵐᵒᵖ)
    (hg : adelicUnitaryGroup.finitePart E s g.unop ∈ integralAdelicUnitaryGroup E ι) :
    (g • V).lattice = V.lattice := by
  -- `(x g)_f = x_f g_f` with `g_f ∈ GL_n(Ô)`.
  have hg' : (g.unop : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 ∈
      (FiniteAdeleRing.integralGL E ι).range := by
    simpa only [adelicUnitaryGroup.coe_finitePart] using
      mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hg
  ext y
  rw [(g • V).mem_lattice_iff_of_frame_snd_eq_mul hg'
    (by rw [frame_smul, Prod.snd_mul, Units.val_mul]), mem_lattice_iff, Matrix.coe_units_inv]

/-! ### The standard space -/

variable (E ι) in
/-- The **standard space** `I_n = (1_n, 1)`: the standard hermitian form `⟨1, …, 1⟩` on `E^n`
with the trivial adelic frame, of signs `(1, …, 1)`. -/
def standard : FramedHermitianSpace E (1 : ι → ℤˣ) where
  gram := 1
  frame := 1
  star_mul_gram_mul_fst := by simp
  star_mul_gram_mul_snd := by simp

/-- The Gram matrix of the standard space is `1_n`. -/
@[simp]
theorem gram_standard : (standard E ι).gram = 1 :=
  (rfl)

/-- The frame of the standard space is `1`. -/
@[simp]
theorem frame_standard : (standard E ι).frame = 1 :=
  (rfl)

/-- The finite rational embedding of the standard space maps the matrix entries into `𝔸_f`: its
frame is `1`. -/
theorem coe_finiteRationalEmbedding_standard (γ : unitaryGroupOf (standard E ι).gram) :
    ((standard E ι).finiteRationalEmbedding γ : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) γ := by
  rw [coe_finiteRationalEmbedding, frame_standard, Prod.snd_one, inv_one, one_mul, mul_one]

/-- The archimedean rational embedding of the standard space maps the matrix entries into `E_∞`:
its frame is `1`. -/
theorem coe_infiniteRationalEmbedding_standard (γ : unitaryGroupOf (standard E ι).gram) :
    ((standard E ι).infiniteRationalEmbedding γ : GL ι (InfiniteAdeleRing E)) =
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) γ := by
  rw [coe_infiniteRationalEmbedding, frame_standard, Prod.fst_one, inv_one, one_mul, mul_one]

/-- **The rational points of the standard space** are the elements of `G_f` whose entries lie in
`E`. -/
theorem mem_finiteRationalPoints_standard_iff {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ (standard E ι).finiteRationalPoints ↔
      ∀ i j, ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j ∈ (algebraMap E 𝔸ᶠ[E]).range := by
  rw [← GeneralLinearGroup.mem_range_map_iff, mem_finiteRationalPoints_iff]
  simp only [frame_standard, Prod.snd_one, inv_one, one_mul, mul_one]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, hγ⟩, fun ⟨γ, hγ⟩ ↦ ⟨⟨γ, ?_⟩, hγ⟩⟩
  -- `γ` preserves the standard form, as its image `g` does.
  have hγ' : (γ : Matrix ι ι E).map (algebraMap E 𝔸ᶠ[E]) = (g : GL ι 𝔸ᶠ[E]) :=
    congrArg Units.val hγ
  have hg := mem_unitaryGroupOf_iff.1 (unitaryGroupOf_one.ge g.property)
  rw [← hγ'] at hg
  rw [gram_standard, mem_unitaryGroupOf_iff]
  refine Matrix.map_injective (FiniteAdeleRing.algebraMap_injective E
    (RingOfIntegers.not_isField E)) ?_
  simpa only [Matrix.map_mul, star_eq_conjTranspose, Matrix.map_one _ (map_zero _) (map_one _),
    conjTranspose_map _ fun x ↦ algebraMap_star_comm x] using hg

/-- **The lattice of the standard space is `𝓞_E^n`.** -/
theorem mem_lattice_standard_iff {y : ι → E} :
    y ∈ (standard E ι).lattice ↔ ∀ i, y i ∈ (algebraMap (𝓞 E) E).range := by
  simp [mem_lattice_iff, FiniteAdeleRing.algebraMap_mem_integralAdeles_iff]

end FramedHermitianSpace

end TauCeti
