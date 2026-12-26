/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# Weak homotopy equivalences realize to homotopy equivalences

A map `f : X ⟶ Y` of simplicial sets is a weak homotopy equivalence in the sense of
`SSet.IsWeakHomotopyEquivalence` when it induces a bijection on homotopy classes of maps into every
Kan complex. We show that its geometric realization `|f| : |X| ⟶ |Y|` is then a homotopy
equivalence (`SSet.IsWeakHomotopyEquivalence.toTopHomotopyEquiv`). Hence `f` is a weak equivalence
of the Kan–Quillen model structure, whose weak equivalences are the maps with weakly homotopy
equivalent realizations (`SSet.modelCategoryQuillen.weakEquivalence_of_isWeakHomotopyEquivalence`).

The test objects are the singular simplicial sets `Sing T` of spaces, which are Kan complexes, and
bijectivity for these is enough (`SSet.exists_homotopyEquiv_toFun_eq_toTop_map`). Maps
`X ⟶ Sing T` are homotopic exactly when their adjoints `|X| ⟶ T` are
(`SSet.nonempty_homotopy_iff_homotopic_homEquiv_symm`), so `f` induces a bijection between the
homotopy classes of maps `|Y| ⟶ T` and `|X| ⟶ T`, for every space `T`. Taking `T = |X|`, the
identity of `|X|` is homotopic to `g ∘ |f|` for some `g : |Y| ⟶ |X|`. Taking `T = |Y|`, the maps
`|f| ∘ g` and the identity of `|Y|` become homotopic after composing with `|f|`, hence are
homotopic.

The intermediate construction `SSet.toTopHomotopyEquivOfHomotopyUnit` uses only the chosen map
into the singular complex and the two homotopies to the adjunction units.

Anodyne extensions are monomorphisms and weak homotopy equivalences
(`SSet.anodyneExtensions.isWeakHomotopyEquivalence`), so they are trivial cofibrations of the
Kan–Quillen model structure
(`SSet.modelCategoryQuillen.anodyneExtensions_le_trivialCofibrations`). The converse inclusion,
that every trivial cofibration is anodyne, is not proved here.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Sections I.4 and I.11.
* J. Lurie, *Kerodon*, Definition 3.1.7.12 (Tag 00UA).
-/

public section

open CategoryTheory HomotopicalAlgebra Simplicial

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- If precomposition with `f : X ⟶ Y` induces a bijection `π₀ Fun(Y, Sing T) → π₀ Fun(X, Sing T)`
for every space `T`, then its realization `|f| : |X| ⟶ |Y|` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_toFun_eq_toTop_map (f : X ⟶ Y)
    (hf : ∀ T : TopCat.{u},
      Function.Bijective (mapπ₀ ((MonoidalClosed.pre f).app (TopCat.toSSet.obj T)))) :
    ∃ e : ContinuousMap.HomotopyEquiv |X| |Y|, e.toFun = (toTop.map f).hom := by
  have hf' (T : TopCat.{u}) := (bijective_mapπ₀_pre_app_iff_homotopy f _).1 (hf T)
  -- The homotopy inverse `|Y| ⟶ |X|` is adjoint to a map `h : Y ⟶ Sing |X|` such that `f ≫ h` is
  -- homotopic to the unit `X ⟶ Sing |X|` of the realization–singular adjunction.
  obtain ⟨h, ⟨H⟩⟩ := (hf' |X|).1 (sSetTopAdj.unit.app X)
  refine ⟨toTopHomotopyEquivOfHomotopyUnit f h ⟨H⟩ ((hf' |Y|).2 _ _ ?_),
    toTopHomotopyEquivOfHomotopyUnit_toFun ..⟩
  have H' := H.postcomp (TopCat.toSSet.map (toTop.map f))
  rw [Category.assoc, sSetTopAdj.unit_naturality] at H'
  exact ⟨H'⟩

namespace IsWeakHomotopyEquivalence

variable (f : X ⟶ Y) [IsWeakHomotopyEquivalence f]

/-- The realization of a weak homotopy equivalence `f : X ⟶ Y` is a homotopy equivalence. -/
noncomputable def toTopHomotopyEquiv : ContinuousMap.HomotopyEquiv |X| |Y| :=
  (exists_homotopyEquiv_toFun_eq_toTop_map f fun _ ↦ bijective_mapπ₀_pre_app _).choose

/-- The realization of a weak homotopy equivalence `f` is a homotopy equivalence with underlying
map `|f|`. -/
@[simp]
lemma toTopHomotopyEquiv_toFun : (toTopHomotopyEquiv f).toFun = (toTop.map f).hom :=
  (exists_homotopyEquiv_toFun_eq_toTop_map f fun _ ↦ bijective_mapπ₀_pre_app _).choose_spec

end IsWeakHomotopyEquivalence

namespace modelCategoryQuillen

/-- A weak homotopy equivalence, tested against Kan complexes, is a weak equivalence of the
Kan–Quillen model structure: its realization is a weak homotopy equivalence. -/
theorem weakEquivalence_of_isWeakHomotopyEquivalence (f : X ⟶ Y) [IsWeakHomotopyEquivalence f] :
    WeakEquivalence f := by
  apply (weakEquivalence_iff f).2
  simpa only [IsWeakHomotopyEquivalence.toTopHomotopyEquiv_toFun] using
    (IsWeakHomotopyEquivalence.toTopHomotopyEquiv f).isWeakHomotopyEquivalence

/-- An anodyne extension is a weak equivalence of the Kan–Quillen model structure. -/
theorem weakEquivalence_of_anodyneExtensions {i : X ⟶ Y} (hi : anodyneExtensions i) :
    WeakEquivalence i :=
  have := anodyneExtensions.isWeakHomotopyEquivalence hi
  weakEquivalence_of_isWeakHomotopyEquivalence i

/-- Anodyne extensions are trivial cofibrations of the Kan–Quillen model structure. -/
theorem anodyneExtensions_le_trivialCofibrations :
    anodyneExtensions.{u} ≤ trivialCofibrations SSet.{u} := fun _ _ i hi ↦
  have := weakEquivalence_of_anodyneExtensions hi
  ⟨anodyneExtensions_le_monomorphisms i hi, mem_weakEquivalences i⟩

end modelCategoryQuillen

end SSet
