/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# The adelic unitary group as a product over the places

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector, `G_∞(s) = U(diag s)(E_∞)` the archimedean
adelic unitary group (`TauCeti.infiniteAdelicUnitaryGroup`), `G_f = U(1_n)(𝔸_f)` the finite one
(`TauCeti.finiteAdelicUnitaryGroup`) and `G(s) = G_∞(s) × G_f` (`TauCeti.adelicUnitaryGroup`).

Every infinite place `w` of `E` is complex, and reading the component at `w` of an infinite adele
in `ℂ` through the embedding of `w` (`TauCeti.infiniteAdeleToComplex`) turns the conjugation of
`E_w` into complex conjugation. So `g ↦ (g_w)_w` is an isomorphism of topological groups from
`G_∞(s)` onto the product over the infinite places of the complex unitary groups
`U(diag s) ≅ U(p, q)` (`TauCeti.infiniteAdelicUnitaryGroup.placeEquiv`), and `g ↦ (g_∞, g_f)` is
one from `G(s)` onto `G_∞(s) × G_f` (`TauCeti.adelicUnitaryGroup.prodEquiv`). These groups are
second countable and σ-compact, as needed for product Haar measures.

## Main definitions

* `TauCeti.infiniteAdeleToComplex E w`: the ring homomorphism `E_∞ → ℂ` at an infinite place `w`,
  and `TauCeti.infiniteAdeleHomeomorphPi E`: the homeomorphism `E_∞ ≃ ∏_w ℂ`.
* `TauCeti.infiniteAdelicUnitaryGroup.proj s w`: the component `G_∞(s) → U(diag s)(ℂ)` at `w`, and
  `TauCeti.infiniteAdelicUnitaryGroup.ofPlaces s`: the element with prescribed components.
* `TauCeti.infiniteAdelicUnitaryGroup.placeEquiv E s`: `G_∞(s) ≃ ∏_w U(diag s)(ℂ)`.
* `TauCeti.adelicUnitaryGroup.prodEquiv E s`: `G(s) ≃ G_∞(s) × G_f`.

## Main results

* `Matrix.ext_map_infiniteAdeleToComplex`: matrices over `E_∞` are determined by their images in
  `ℂ` at the infinite places.
* Instances: `G_∞(s)`, `G_f`, `G(s)` and `U(diag s)(ℂ)` are second countable, `G_∞(s)` and
  `U(diag s)(ℂ)` are σ-compact, the Haar measure of `G_f` is σ-finite, and multiplication on
  `G(s)` is measurable.

## Provenance

Ported from `New.GInf` and `New.G` in `src/Lib/Adelic/Unitary/Defs.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), where `G_∞(s)` is by definition the product over the
infinite places of the complex unitary groups and `G(s)` is the product type `G_∞(s) × G_f`. Here
both are the unitary groups over the adeles of main, and the isomorphisms identify them with those
products.
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix Topology
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-! ### The infinite adeles read in `ℂ` at an infinite place -/

variable (E) in
/-- The ring homomorphism `E_∞ → ℂ` at an infinite place `w`: the component at `w`, read in `ℂ`
through the embedding of `w`. -/
def infiniteAdeleToComplex (w : InfinitePlace E) : InfiniteAdeleRing E →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)

omit [NumberField E] [IsCMField E] in
/-- `infiniteAdeleToComplex E w a` is the component `a w`, read in `ℂ`. -/
@[simp]
theorem infiniteAdeleToComplex_apply (w : InfinitePlace E) (a : InfiniteAdeleRing E) :
    infiniteAdeleToComplex E w a = InfinitePlace.Completion.extensionEmbedding w (a w) :=
  (rfl)

omit [NumberField E] [IsCMField E] in
/-- The map `E_∞ → ℂ` at an infinite place is continuous. -/
theorem continuous_infiniteAdeleToComplex (w : InfinitePlace E) :
    Continuous (infiniteAdeleToComplex E w) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp (continuous_apply w)

/-- Read in `ℂ` at an infinite place, the conjugation of `E_∞` is complex conjugation. -/
theorem infiniteAdeleToComplex_star (w : InfinitePlace E) (a : InfiniteAdeleRing E) :
    infiniteAdeleToComplex E w (star a) = star (infiniteAdeleToComplex E w a) :=
  InfiniteAdeleRing.extensionEmbedding_star_apply a w

omit [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι] in
/-- Matrices over the infinite adeles are equal when their images in `ℂ` at every infinite place
are. -/
theorem _root_.Matrix.ext_map_infiniteAdeleToComplex {M N : Matrix ι ι (InfiniteAdeleRing E)}
    (h : ∀ w, M.map (infiniteAdeleToComplex E w) = N.map (infiniteAdeleToComplex E w)) :
    M = N := by
  refine Matrix.ext fun i j ↦ funext fun w ↦ ?_
  exact (InfinitePlace.Completion.isometry_extensionEmbedding w).injective
    (congr_fun₂ (h w) i j)

variable (E) in
/-- The homeomorphism `E_∞ ≃ ∏_w ℂ` given by the components read in `ℂ`. -/
def infiniteAdeleHomeomorphPi : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ) :=
  Homeomorph.piCongrRight fun w ↦
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex w)).toHomeomorph

/-- The infinite adele `(infiniteAdeleHomeomorphPi E).symm x` has component `x w` at `w`, read in
`ℂ`. -/
@[simp]
theorem extensionEmbedding_infiniteAdeleHomeomorphPi_symm_apply (x : InfinitePlace E → ℂ)
    (w : InfinitePlace E) :
    InfinitePlace.Completion.extensionEmbedding w ((infiniteAdeleHomeomorphPi E).symm x w) = x w :=
  congr_fun ((infiniteAdeleHomeomorphPi E).apply_symm_apply x) w

/-! ### `G_∞(s)` as a product over the infinite places -/

namespace infiniteAdelicUnitaryGroup

variable {s : ι → ℤˣ}

omit [NumberField E] [IsCMField E] [Fintype ι] in
/-- Read in `ℂ` at an infinite place, the sign form `diag(s)` over `E_∞` is `diag(s)` over `ℂ`. -/
theorem diagonal_map_infiniteAdeleToComplex (s : ι → ℤˣ) (w : InfinitePlace E) :
    (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)).map (infiniteAdeleToComplex E w) =
      diagonal fun i ↦ ((s i : ℤ) : ℂ) := by
  simp [diagonal_map]

variable (s) in
/-- The component `G_∞(s) → U(diag s)(ℂ)` at an infinite place `w`, read in `ℂ` through the
embedding of `w`. -/
def proj (w : InfinitePlace E) :
    infiniteAdelicUnitaryGroup E s →* unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) :=
  ((GeneralLinearGroup.map (infiniteAdeleToComplex E w)).comp
      (infiniteAdelicUnitaryGroup E s).subtype).codRestrict _ fun g ↦ by
    have h := map_mem_unitaryGroupOf (infiniteAdeleToComplex_star w) g.property
    rw [diagonal_map_infiniteAdeleToComplex] at h
    rwa [MonoidHom.comp_apply, Subgroup.coe_subtype]

/-- The matrix of the component of `g ∈ G_∞(s)` at `w` is the matrix of `g` read in `ℂ` at `w`. -/
@[simp]
theorem coe_proj (w : InfinitePlace E) (g : infiniteAdelicUnitaryGroup E s) :
    ((proj s w g : GL ι ℂ) : Matrix ι ι ℂ) =
      ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _).map (infiniteAdeleToComplex E w) :=
  (rfl)

variable (s) in
/-- The element of `G_∞(s)` with prescribed components `p w ∈ U(diag s)(ℂ)` at the infinite places
`w`. -/
def ofPlaces (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    infiniteAdelicUnitaryGroup E s :=
  unitaryGroupOf.ofMatrix (isUnit_diagonal_intCast_units s)
    (Matrix.of fun i j ↦ (infiniteAdeleHomeomorphPi E).symm fun w ↦
      ((p w : GL ι ℂ) : Matrix ι ι ℂ) i j)
    (Matrix.ext_map_infiniteAdeleToComplex fun w ↦ by
      have hp : (Matrix.of fun i j ↦ (infiniteAdeleHomeomorphPi E).symm fun w ↦
          ((p w : GL ι ℂ) : Matrix ι ι ℂ) i j).map (infiniteAdeleToComplex E w) =
          ((p w : GL ι ℂ) : Matrix ι ι ℂ) := by
        ext i j
        simp
      rw [Matrix.map_mul, Matrix.map_mul, star_eq_conjTranspose,
        conjTranspose_map _ (infiniteAdeleToComplex_star w), hp,
        diagonal_map_infiniteAdeleToComplex, ← star_eq_conjTranspose]
      exact mem_unitaryGroupOf_iff.1 (p w).property)

/-- The matrix of `ofPlaces s p` has, at every infinite place `w`, the entries of `p w`. -/
@[simp]
theorem coe_ofPlaces (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    ((ofPlaces s p : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _) =
      Matrix.of fun i j ↦ (infiniteAdeleHomeomorphPi E).symm fun w ↦
        ((p w : GL ι ℂ) : Matrix ι ι ℂ) i j :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The component at `w` of the element with components `p` is `p w`. -/
@[simp]
theorem proj_ofPlaces (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))
    (w : InfinitePlace E) : proj s w (ofPlaces s p) = p w :=
  unitaryGroupOf.ext <| by ext i j; simp

variable (E s) in
/-- **`G_∞(s)` is the product of the complex unitary groups over the infinite places**: the
components read in `ℂ`, `g ↦ (g_w)_w`, form an isomorphism of topological groups
`G_∞(s) ≃ ∏_w U(diag s)(ℂ)`. -/
def placeEquiv : infiniteAdelicUnitaryGroup E s ≃ₜ*
    (InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) where
  toFun g w := proj s w g
  invFun := ofPlaces s
  left_inv g := unitaryGroupOf.ext <| Matrix.ext_map_infiniteAdeleToComplex fun w ↦ by
    rw [← coe_proj, ← coe_proj, proj_ofPlaces]
  right_inv p := funext fun w ↦ proj_ofPlaces p w
  map_mul' g h := funext fun w ↦ map_mul (proj s w) g h
  continuous_toFun := continuous_pi fun w ↦
    (unitaryGroupOf.isClosedEmbedding_val (isUnit_diagonal_intCast_units s)).continuous_iff.2 <|
      unitaryGroupOf.continuous_val.matrix_map (continuous_infiniteAdeleToComplex w)
  continuous_invFun := by
    refine (unitaryGroupOf.isClosedEmbedding_val
      (isUnit_diagonal_intCast_units s)).continuous_iff.2 ?_
    simp_rw [Function.comp_def, coe_ofPlaces]
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      (infiniteAdeleHomeomorphPi E).symm.continuous.comp <| continuous_pi fun w ↦
        (unitaryGroupOf.continuous_val.comp (continuous_apply w)).matrix_elem i j

/-- The component of `placeEquiv E s g` at `w` is the component of `g` at `w`. -/
@[simp]
theorem placeEquiv_apply (g : infiniteAdelicUnitaryGroup E s) (w : InfinitePlace E) :
    placeEquiv E s g w = proj s w g :=
  (rfl)

/-- The inverse of `placeEquiv E s` is `ofPlaces s`. -/
@[simp]
theorem placeEquiv_symm_apply
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    (placeEquiv E s).symm p = ofPlaces s p :=
  (rfl)

instance : SecondCountableTopology (infiniteAdelicUnitaryGroup E s) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance : SecondCountableTopology (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance : SigmaCompactSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :=
  (unitaryGroupOf.isClosedEmbedding_val (isUnit_diagonal_intCast_units s)).sigmaCompactSpace

instance : SigmaCompactSpace (infiniteAdelicUnitaryGroup E s) :=
  (placeEquiv E s).toHomeomorph.isClosedEmbedding.sigmaCompactSpace

end infiniteAdelicUnitaryGroup

/-! ### `G(s)` as the product of `G_∞(s)` and `G_f` -/

namespace adelicUnitaryGroup

variable (E) in
/-- **`G(s)` is the product of `G_∞(s)` and `G_f`** as a topological group:
`g ↦ (g_∞, g_f)`. -/
def prodEquiv (s : ι → ℤˣ) :
    adelicUnitaryGroup E s ≃ₜ* infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι where
  toFun g := (infinitePart E s g, finitePart E s g)
  invFun x := ⟨((x.1 : GL ι (InfiniteAdeleRing E)), (x.2 : GL ι 𝔸ᶠ[E])), x.1.property, x.2.property⟩
  left_inv g := Subtype.ext <| Prod.ext (coe_infinitePart g) (coe_finitePart g)
  right_inv _ := Prod.ext (Subtype.ext (coe_infinitePart _)) (Subtype.ext (coe_finitePart _))
  map_mul' g h := Prod.ext (map_mul _ g h) (map_mul _ g h)
  continuous_toFun := (continuous_infinitePart s).prodMk (continuous_finitePart s)
  continuous_invFun := continuous_induced_rng.2 <|
    continuous_subtypeVal.prodMap continuous_subtypeVal

variable {s : ι → ℤˣ}

/-- `prodEquiv E s g = (g_∞, g_f)`. -/
@[simp]
theorem prodEquiv_apply (g : adelicUnitaryGroup E s) :
    prodEquiv E s g = (infinitePart E s g, finitePart E s g) :=
  (rfl)

/-- The archimedean component of `(prodEquiv E s).symm (x, y)` is `x`. -/
@[simp]
theorem prodEquiv_symm_apply_fst
    (x : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι) :
    ((prodEquiv E s).symm x : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 =
      (x.1 : GL ι (InfiniteAdeleRing E)) :=
  (rfl)

/-- The finite component of `(prodEquiv E s).symm (x, y)` is `y`. -/
@[simp]
theorem prodEquiv_symm_apply_snd
    (x : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι) :
    ((prodEquiv E s).symm x : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 = (x.2 : GL ι 𝔸ᶠ[E]) :=
  (rfl)

instance : SecondCountableTopology (finiteAdelicUnitaryGroup E ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance : SecondCountableTopology (adelicUnitaryGroup E s) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance : SigmaFinite (finiteAdelicUnitaryGroup.haar E ι) :=
  Measure.IsHaarMeasure.sigmaFinite _

instance : MeasurableMul (adelicUnitaryGroup E s) :=
  ContinuousMul.measurableMul

end adelicUnitaryGroup

end TauCeti
