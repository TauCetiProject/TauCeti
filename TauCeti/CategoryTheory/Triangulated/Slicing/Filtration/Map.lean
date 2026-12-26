/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import TauCeti.CategoryTheory.Triangulated.Slicing.Basic
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The image of a Harder–Narasimhan filtration under a triangulated functor

A triangulated functor `F : C ⥤ D` carries zero objects to zero objects and distinguished triangles
to distinguished triangles, and a faithful one carries nonzero objects to nonzero objects. So a
faithful triangulated functor carries a Harder–Narasimhan filtration `E₀ → E₁ → ⋯ → Eₙ ≅ E`, with
`E₀` a zero object and factors `Aᵢ` of phases `φᵢ`, to the filtration
`F.obj E₀ → F.obj E₁ → ⋯ → F.obj Eₙ ≅ F.obj E` with factors `F.obj Aᵢ` of the same phases, for any
family of properties of objects of `D` that contains the objects `F.obj Aᵢ` at these phases.

## Main definitions

* `TauCeti.HNFiltration.map`: the image of a Harder–Narasimhan filtration under a faithful
  triangulated functor.

## References

* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `Symmetry/Autoequivalence/Slicing/Transport.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/` (MIT licence), whose
  `HNFiltration.mapF` is the counterpart of `HNFiltration.map`.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace HNFiltration

variable {P : ℝ → ObjectProperty C} {Q : ℝ → ObjectProperty D} {E : C} (G : HNFiltration P E)
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Faithful]
  (hQ : ∀ i, Q (G.phase i) (F.obj (G.factor i)))

-- The body is not exposed, so the rewrite rules are written by hand rather than by `@[simps]`;
-- those for the fields other than `n` are stated at the indices of the image filtration
/-- The image of a Harder–Narasimhan filtration of `E` for `P` under a faithful triangulated
functor `F`, as a filtration of `F.obj E` for `Q` when `Q φᵢ` contains the image of the factor `Aᵢ`
for every `i`: the steps, the maps and the factors are the images under `F`, and the phases are
unchanged. -/
def map : HNFiltration Q (F.obj E) where
  n := G.n
  obj i := F.obj (G.obj i)
  isZero_obj_zero := F.map_isZero G.isZero_obj_zero
  isoTop := F.mapIso G.isoTop
  mor i := F.map (G.mor i)
  factor i := F.obj (G.factor i)
  phase := G.phase
  phase_strictAnti := G.phase_strictAnti
  exists_distTriang i :=
    let ⟨_, _, hT⟩ := G.exists_distTriang i
    ⟨_, _, F.map_distinguished _ hT⟩
  not_isZero_factor i h := G.not_isZero_factor i (F.isZero_of_isZero_obj h)
  mem_factor := hQ

/-- The image of a filtration has the same number of factors. -/
@[simp]
lemma map_n : (G.map F hQ).n = G.n :=
  (rfl)

/-- The steps of `G.map F hQ` at its own indices: the step at `j : Fin ((G.map F hQ).n + 1)` is
`F.obj Eⱼ`, with `j` carried to `Fin (G.n + 1)` along `HNFiltration.map_n`. -/
@[simp]
lemma map_obj (j : Fin ((G.map F hQ).n + 1)) :
    (G.map F hQ).obj j = F.obj (G.obj (j.cast (congrArg (· + 1) (G.map_n F hQ)))) :=
  (rfl)

/-- The factors of `G.map F hQ` at its own indices: the factor at `j : Fin (G.map F hQ).n` is
`F.obj Aⱼ`, with `j` carried to `Fin G.n` along `HNFiltration.map_n`. -/
@[simp]
lemma map_factor (j : Fin (G.map F hQ).n) :
    (G.map F hQ).factor j = F.obj (G.factor (j.cast (G.map_n F hQ))) :=
  (rfl)

/-- The maps of `G.map F hQ` at its own indices: the map at `j : Fin (G.map F hQ).n` is the image
of `Eⱼ → Eⱼ₊₁`, with `j` carried to `Fin G.n` along `HNFiltration.map_n` and its source and target
identified by `HNFiltration.map_obj`. -/
@[simp]
lemma map_mor (j : Fin (G.map F hQ).n) :
    (G.map F hQ).mor j = eqToHom (X := (G.map F hQ).obj j.castSucc) (by simp) ≫
      F.map (G.mor (j.cast (G.map_n F hQ))) ≫
        eqToHom (Y := (G.map F hQ).obj j.succ) (by simp) :=
  -- both `eqToHom`s are identities and `(G.map F hQ).mor j` is the image of the map of `G`
  (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- The isomorphism `F.obj Eₙ ≅ F.obj E` of `G.map F hQ` is the image of `Eₙ ≅ E`, with the top
step of `G.map F hQ` identified by `HNFiltration.map_obj`. -/
@[simp]
lemma map_isoTop : (G.map F hQ).isoTop = eqToIso (by simp) ≪≫ F.mapIso G.isoTop :=
  -- the `eqToIso` is the identity and `(G.map F hQ).isoTop` is the image of `G.isoTop`
  Iso.ext (Category.id_comp _).symm

/-- The phases of `G.map F hQ` at its own indices: the phase at `j : Fin (G.map F hQ).n` is `φⱼ`,
with `j` carried to `Fin G.n` along `HNFiltration.map_n`. -/
@[simp]
lemma map_phase (j : Fin (G.map F hQ).n) :
    (G.map F hQ).phase j = G.phase (j.cast (G.map_n F hQ)) :=
  (rfl)

/-- The phases of `G.map F hQ` are those of `G`. -/
@[simp]
lemma range_map_phase : Set.range (G.map F hQ).phase = Set.range G.phase := by
  have : (G.map F hQ).phase = G.phase ∘ finCongr (G.map_n F hQ) := by
    ext
    simp
  rw [this, EquivLike.range_comp]

/-- The image of a filtration has a factor whenever the filtration has a factor. -/
instance [NeZero G.n] : NeZero (G.map F hQ).n :=
  ⟨by simpa using NeZero.ne G.n⟩

end HNFiltration

end TauCeti
