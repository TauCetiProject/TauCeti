/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable

/-!
# Restriction of a Cartan datum to a set of simple roots

Let `D` be a Cartan datum on the lattices `X` and `Y`, with simple roots indexed by `ι`, and let
`f : κ ↪ ι`. The restriction of `D` along `f` is the datum on the same lattices, with the same
pairing, whose simple roots and coroots are the `α_(f j)` and `h_(f j)`. For the based root datum of
a reductive group and the inclusion of a subset `J` of the simple roots, it is the datum of the
standard Levi subgroup of `J`: the torus does not change, and only the simple roots in `J` are kept.

## Main definitions

* `TauCeti.CartanDatum.restrict`: the restriction of a Cartan datum along an embedding of index
  types.

## Main results

* `TauCeti.CartanDatum.cartan_restrict`: the Cartan matrix of the restriction is a submatrix.
* `TauCeti.CartanDatum.toSymmetrizableDatum_restrict`: restriction commutes with passing to the
  matrix datum.
* `TauCeti.CartanDatum.reflection_restrict`, `TauCeti.CartanDatum.coreflection_restrict`: the simple
  reflections of the restriction are simple reflections of the datum.
* `TauCeti.CartanDatum.IsDominant.restrict`: a dominant weight is dominant for the restriction.
* `TauCeti.CartanDatum.IsFiniteType.restrict`: a restriction of a datum of finite type is of finite
  type.
* `TauCeti.CartanDatum.linearCombination_root_restrict`,
  `TauCeti.CartanDatum.degreeTorus_restrict`: root lattice elements and toral directions of
  degrees supported on the image.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §2.2.
* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155-197, §4.6.
-/

public section

namespace TauCeti.CartanDatum

variable {ι κ μ X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The restriction of a Cartan datum along an embedding `f : κ ↪ ι` of index types: the same
lattices and pairing, with the simple roots `α_(f j)`, the simple coroots `h_(f j)` and the
symmetrizer `d_(f j)`. It lifts `TauCeti.SymmetrizableDatum.restrict` to the lattices. -/
def restrict (f : κ ↪ ι) : CartanDatum κ X Y where
  pairing := D.pairing
  root := D.root ∘ f
  coroot := D.coroot ∘ f
  linearIndependent_root := D.linearIndependent_root.comp f f.injective
  linearIndependent_coroot := D.linearIndependent_coroot.comp f f.injective
  pairing_root_coroot_self j := D.pairing_root_coroot_self (f j)
  pairing_root_coroot_nonpos hij := D.pairing_root_coroot_nonpos (f.injective.ne hij)
  symmetrizer := D.symmetrizer ∘ f
  symmetrizer_pos j := D.symmetrizer_pos (f j)
  symmetrizer_mul_pairing i j := D.symmetrizer_mul_pairing (f i) (f j)

variable (f : κ ↪ ι)

-- `(rfl)`, not `rfl`: the body of `restrict` is not exposed.
@[simp]
lemma restrict_pairing : (D.restrict f).pairing = D.pairing := (rfl)

@[simp]
lemma restrict_root : (D.restrict f).root = D.root ∘ f := (rfl)

@[simp]
lemma restrict_coroot : (D.restrict f).coroot = D.coroot ∘ f := (rfl)

@[simp]
lemma restrict_symmetrizer : (D.restrict f).symmetrizer = D.symmetrizer ∘ f := (rfl)

/-- The Cartan matrix of a restriction is a submatrix of the Cartan matrix. -/
@[simp]
lemma cartan_restrict : (D.restrict f).cartan = D.cartan.submatrix f f := by
  ext i j
  simp only [cartan_apply, restrict_pairing, restrict_root, restrict_coroot,
    Function.comp_apply, Matrix.submatrix_apply]

/-- Restriction commutes with passing to the underlying matrix datum. -/
@[simp]
lemma toSymmetrizableDatum_restrict :
    (D.restrict f).toSymmetrizableDatum = D.toSymmetrizableDatum.restrict f := by
  ext <;> simp

/-- The restriction along the identity is the datum itself. -/
@[simp]
lemma restrict_refl : D.restrict (.refl ι) = D := (rfl)

/-- The restriction of a restriction is the restriction along the composite. -/
@[simp]
lemma restrict_restrict (g : μ ↪ κ) : (D.restrict f).restrict g = D.restrict (g.trans f) := (rfl)

/-! ### Reflections and toral directions -/

/-- The simple reflection of the restriction at `j`, on the weight lattice `X`, is the simple
reflection of the datum at `f j`. -/
@[simp]
lemma reflection_restrict (j : κ) : (D.restrict f).reflection j = D.reflection (f j) := by
  ext x
  simp [reflection_apply]

/-- The simple reflection of the restriction at `j`, on the coweight lattice `Y`, is the simple
reflection of the datum at `f j`. -/
@[simp]
lemma coreflection_restrict (j : κ) : (D.restrict f).coreflection j = D.coreflection (f j) := by
  ext y
  simp [coreflection_apply]

/-- The toral direction `dⱼhⱼ` of the restriction is that of the datum at `f j`. -/
@[simp]
lemma simpleTorus_restrict (j : κ) : (D.restrict f).simpleTorus j = D.simpleTorus (f j) := by
  simp [simpleTorus_def]

/-- The toral direction of a degree for the restriction is that of its image. -/
lemma degreeTorus_restrict (ν : κ →₀ ℕ) :
    (D.restrict f).degreeTorus ν = D.degreeTorus (ν.mapDomain f) := by
  have h : (D.restrict f).simpleTorus = D.simpleTorus ∘ f := funext (D.simpleTorus_restrict f)
  rw [degreeTorus_def, degreeTorus_def, Finsupp.linearCombination_mapDomain, h]

/-- An integral combination of the simple roots of the restriction, as a combination of the simple
roots of the datum. -/
lemma linearCombination_root_restrict (c : κ →₀ ℤ) :
    Finsupp.linearCombination ℤ (D.restrict f).root c =
      Finsupp.linearCombination ℤ D.root (c.mapDomain f) := by
  rw [Finsupp.linearCombination_mapDomain, restrict_root]

/-- The Serre exponents of the restriction are those of the datum at the images. -/
@[simp]
lemma serreLength_restrict (i j : κ) :
    (D.restrict f).serreLength i j = D.serreLength (f i) (f j) := by
  simp [serreLength_def]

/-! ### Weights -/

/-- The value of a weight on the coroot of the restriction at `j` is that on `h_(f j)`. -/
@[simp]
lemma coweight_restrict (lam : X) (j : κ) :
    (D.restrict f).coweight lam j = D.coweight lam (f j) := by
  simp [coweight_def]

/-- A weight is dominant for the restriction exactly when it is nonnegative on the coroots
`h_(f j)`. -/
lemma isDominant_restrict_iff {lam : X} :
    (D.restrict f).IsDominant lam ↔ ∀ j, 0 ≤ D.coweight lam (f j) := by
  simp [isDominant_iff]

variable {D} in
/-- A dominant weight is dominant for every restriction. -/
lemma IsDominant.restrict {lam : X} (h : D.IsDominant lam) : (D.restrict f).IsDominant lam :=
  (D.isDominant_restrict_iff f).2 fun j => D.isDominant_iff.1 h (f j)

/-! ### Finite type -/

variable {D} in
/-- A restriction of a datum of finite type is of finite type. -/
theorem IsFiniteType.restrict [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : D.IsFiniteType) : (D.restrict f).IsFiniteType := by
  rw [isFiniteType_iff_isFiniteType_cartan, cartan_restrict]
  exact (D.isFiniteType_iff_isFiniteType_cartan.1 h).submatrix f.injective

end TauCeti.CartanDatum
