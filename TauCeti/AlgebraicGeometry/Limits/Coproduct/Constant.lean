/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Scheme.LocallyConstant
public import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.Topology.Compactness.LocallyFinite
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Over

/-!
# Coproducts of copies of a base scheme

The disjoint union of copies of a scheme carries its canonical structure over that scheme.
Each summand is open and closed. The maps over the base from a scheme `T` are the locally constant
functions on `T` with values in the index set (`sigmaConstOverHomEquiv`); in particular a map from a
connected scheme factors through one summand. Sections of a presheaf on the slice whose presheaf of
pairs is a Zariski sheaf glue uniquely from restrictions to the summands.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u v

noncomputable section

variable {S : Scheme.{u}}

/-- A coproduct of copies of the base regarded as a scheme over the base. -/
@[expose]
def sigmaConstOver (ι : Type v) [Small.{u} ι] : Over S :=
  sigmaOver fun _ : ι ↦ Over.mk (𝟙 S)

/-- The inclusion of one copy of the base into the coproduct. -/
abbrev sigmaConstOverι {ι : Type v} [Small.{u} ι] (i : ι) :
    Over.mk (𝟙 S) ⟶ sigmaConstOver (S := S) ι :=
  sigmaOverι (fun _ : ι ↦ Over.mk (𝟙 S)) i

variable {ι : Type v} [Small.{u} ι]

/-- The underlying scheme of the coproduct over the base. -/
@[simp]
theorem sigmaConstOver_left : (sigmaConstOver (S := S) ι).left = ∐ fun _ : ι ↦ S := by
  unfold sigmaConstOver
  rfl

/-- The structure map restricts to the identity on each summand. -/
@[simp]
theorem sigmaConstOver_hom :
    (sigmaConstOver (S := S) ι).hom = Sigma.desc (fun _ : ι ↦ 𝟙 S) :=
  (rfl)

/-- The underlying morphism of a summand inclusion is the scheme coprojection. -/
theorem sigmaConstOverι_left (i : ι) :
    (sigmaConstOverι (S := S) i).left = Sigma.ι (fun _ : ι ↦ S) i :=
  sigmaOverι_left _ i

/-- Sections of a presheaf over the base glue on a coproduct of copies of the base when
the associated presheaf of pairs is a Zariski sheaf. -/
theorem existsUnique_section_sigmaConstOver {P : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (hP : Presieve.IsSheaf Scheme.zariskiTopology (Over.sigmaPresheaf P))
    (a : ι → P.obj (op (Over.mk (𝟙 S)))) :
    ∃! s : P.obj (op (sigmaConstOver (S := S) ι)),
      ∀ i, P.map (sigmaConstOverι (S := S) i).op s = a i :=
  existsUnique_section_sigmaOver (fun _ : ι ↦ Over.mk (𝟙 S)) hP a

/-- Each copy of the base is an open subscheme of the coproduct. -/
instance (i : ι) : IsOpenImmersion (sigmaConstOverι (S := S) i).left :=
  inferInstanceAs (IsOpenImmersion (sigmaOverι (fun _ : ι ↦ Over.mk (𝟙 S)) i).left)

/-- Each copy of the base is a closed subscheme of the coproduct. -/
instance (i : ι) : IsClosedImmersion (sigmaConstOverι (S := S) i).left := by
  rw [sigmaConstOverι_left]
  exact isClosedImmersion_sigmaι (fun _ : ι ↦ S) i

/-- The projection from the coproduct of copies of the base is flat. -/
instance : Flat (sigmaConstOver (S := S) ι).hom :=
  inferInstanceAs (Flat (Sigma.desc (fun _ : ι ↦ 𝟙 S)))

/-- The projection from the coproduct of copies of the base is locally of finite presentation. -/
instance : LocallyOfFinitePresentation (sigmaConstOver (S := S) ι).hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Sigma.desc (fun _ : ι ↦ 𝟙 S)))

/-- Infinitely many copies of a nonempty base give a noncompact scheme. -/
theorem not_compactSpace_sigmaConstOver [Infinite ι] [Nonempty S] :
    ¬CompactSpace (sigmaConstOver (S := S) ι).left := by
  rw [sigmaConstOver_left]
  intro h
  let X : ι → Scheme.{u} := fun _ ↦ S
  exact Set.infinite_univ ((locallyFinite_range_sigmaι X).finite_of_compact fun i ↦
    Set.range_nonempty (f := Sigma.ι X i))

/-- A map whose image lies in one summand factors as its structure map followed by the
inclusion of that summand. -/
theorem eq_comp_sigmaConstOverι_of_range_subset {T : Over S}
    (a : T ⟶ sigmaConstOver ι) (i : ι)
    (h : Set.range a.left ⊆ Set.range (sigmaConstOverι (S := S) i).left) :
    a = Over.mkIdTerminal.from T ≫ sigmaConstOverι i := by
  obtain ⟨l, hl⟩ := exists_comp_sigmaOverι_of_range_subset (fun _ : ι ↦ Over.mk (𝟙 S)) a i h
  rw [Over.mkIdTerminal.hom_ext l (Over.mkIdTerminal.from T)] at hl
  exact hl.symm

/-- Two maps into the coproduct agree if, at each point, their images lie in a common
summand. -/
theorem sigmaConstOver_hom_ext {T : Over S} {a b : T ⟶ sigmaConstOver ι}
    (h : ∀ x : T.left, ∃ i : ι,
      a.left x ∈ Set.range (sigmaConstOverι (S := S) i).left ∧
      b.left x ∈ Set.range (sigmaConstOverι (S := S) i).left) : a = b := by
  exact sigmaOver_hom_ext (fun _ : ι ↦ Over.mk (𝟙 S)) h
    (fun _ _ a' b' _ _ ↦ Over.mkIdTerminal.hom_ext a' b')

/-- A map from a connected scheme over the base factors through one copy of the base. -/
theorem exists_eq_comp_sigmaConstOverι_of_connectedSpace {T : Over S} [ConnectedSpace T.left]
    (a : T ⟶ sigmaConstOver ι) :
    ∃ i : ι, a = Over.mkIdTerminal.from T ≫ sigmaConstOverι i := by
  obtain ⟨i, hi⟩ := exists_range_subset_range_sigmaι (fun _ : ι ↦ S) a.left
  refine ⟨i, eq_comp_sigmaConstOverι_of_range_subset a i ?_⟩
  rw [sigmaConstOverι_left]
  exact hi

/-- **Points of a coproduct of copies of the base.** The maps over `S` from `T` to the disjoint
union of copies of `S` indexed by `ι` are the locally constant functions `T → ι`: a map corresponds
to the function sending a point to the index of the summand which contains its image. -/
def sigmaConstOverHomEquiv (T : Over S) : (T ⟶ sigmaConstOver ι) ≃ LocallyConstant T.left ι where
  toFun f := (sigmaIndex fun _ : ι ↦ S).comap f.left.base.hom
  invFun φ := Over.homMk (φ.toSigma T.hom) (φ.toSigma_sigmaDesc T.hom)
  left_inv f := sigmaConstOver_hom_ext fun x ↦ by
    have hx (f : T ⟶ sigmaConstOver ι) {i : ι} (hi : sigmaIndex (fun _ : ι ↦ S) (f.left x) = i) :
        f.left x ∈ Set.range (sigmaConstOverι (S := S) i).left := by
      rw [sigmaConstOverι_left]
      exact (Set.ext_iff.mp (sigmaIndex_fiber (fun _ : ι ↦ S) i) (f.left x)).mp hi
    exact ⟨_, hx _ (LocallyConstant.sigmaIndex_toSigma _ _ x), hx f rfl⟩
  right_inv φ := LocallyConstant.ext (φ.sigmaIndex_toSigma T.hom)

/-- The locally constant function of a map takes at `x` the index of the summand containing the
image of `x`. -/
@[simp]
theorem sigmaConstOverHomEquiv_apply {T : Over S} (f : T ⟶ sigmaConstOver ι) (x : T.left) :
    sigmaConstOverHomEquiv T f x = sigmaIndex (fun _ : ι ↦ S) (f.left x) :=
  (rfl)

/-- The map given by a locally constant function `φ` sends the fibre `φ⁻¹(i)` to the `i`-th summand
by the structure morphism. -/
@[simp]
theorem sigmaConstOverHomEquiv_symm_apply_left {T : Over S} (φ : LocallyConstant T.left ι) :
    ((sigmaConstOverHomEquiv T).symm φ).left = φ.toSigma T.hom :=
  (rfl)

/-- The locally constant function of a map is natural in the source of the map. -/
theorem sigmaConstOverHomEquiv_comp {T T' : Over S} (g : T' ⟶ T) (f : T ⟶ sigmaConstOver ι) :
    sigmaConstOverHomEquiv T' (g ≫ f) = (sigmaConstOverHomEquiv T f).comap g.left.base.hom :=
  (rfl)

/-- The inclusion of the `i`-th summand corresponds to the constant function `i`. -/
-- Not `@[simp]`: `Over.mk_left` simplifies the type of the left-hand side.
theorem sigmaConstOverHomEquiv_ι (i : ι) :
    sigmaConstOverHomEquiv (Over.mk (𝟙 S)) (sigmaConstOverι i) = .const _ i := by
  apply LocallyConstant.ext
  intro x
  rw [sigmaConstOverHomEquiv_apply, sigmaConstOverι_left]
  exact sigmaIndex_ι (fun _ : ι ↦ S) i x

end

end TauCeti.AlgebraicGeometry
