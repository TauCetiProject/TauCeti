/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Preadditive.FunctorCategory

/-!
# Finite Banach–Colmez presentations

A sympathetic Vector Space `W` (`TauCeti.SympatheticVectorSpace`) is a *Banach–Colmez space* when
it is built from the affine spaces `𝕍^d : Λ ↦ Λ^d` and finite-dimensional constant `ℚ_p`-vector
spaces by one extension and one quotient: there is a Vector Space `Y` with short exact sequences

```text
0 → V₁ → Y → 𝕍^d → 0,        0 → V₂ → Y → W → 0,
```

where `V₁` and `V₂` are the constant Vector Spaces of finite-dimensional `ℚ_p`-vector spaces. The
presentation has a *Dimension* `(d, dim V₁ - dim V₂)`: its dimension `d` counts the copies of the
affine line, and its height counts the `ℚ_p`-lines added in the first sequence minus those removed
in the second. In this file these two integers are invariants of the presentation, not of `W`.
For the classical base `C = ℂ_p`, Colmez's Dimension theorem shows that they do not depend on the
chosen presentation, so that they define the Dimension `(dim W, ht W)` of `W`; its proof uses the
abelian structure of the category of Banach–Colmez spaces. No such independence is claimed, or
true in general, for the other base fields `C` allowed here.

This file sets up presentations (`TauCeti.SympatheticVectorSpace.BanachColmezPresentation`) and
the predicate `TauCeti.SympatheticVectorSpace.IsBanachColmez`, transports presentations along
isomorphisms, and stabilizes them: adding the same finite-dimensional space `U` to `Y`, `V₁` and
`V₂` gives a presentation of the same space with the same dimension and height. It also gives the
basic presentations:

* `𝕍^d` has the tautological presentation, of Dimension `(d, 0)`;
* the constant Vector Space of a `ℚ_p`-vector space of dimension `h` has a presentation of
  Dimension `(0, h)`;
* the cokernel of a monomorphism from a constant Vector Space `V` into `𝕍^d` has a presentation
  of Dimension `(d, -dim V)`. A nonzero map from a constant line into `𝕍^d` is a monomorphism
  (`TauCeti.SympatheticVectorSpace.mono_of_finrank_eq_one`), so `𝕍^1 / ℚ_p` has a presentation of
  Dimension `(1, -1)`.

## Main definitions

* `TauCeti.SympatheticVectorSpace.BanachColmezPresentation W`: a finite Banach–Colmez
  presentation of `W`, with its dimension `dim` and its height
  `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.height`.
* `TauCeti.SympatheticVectorSpace.IsBanachColmez W`: `W` has a finite Banach–Colmez presentation
  (`TauCeti.SympatheticVectorSpace.isBanachColmez_iff`).
* `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.addConst`: the presentation stabilized
  by a finite-dimensional space.

## Main results

* `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.height_addConst`: stabilization keeps
  the height.
* `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.affine`,
  `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.const`,
  `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.cokernel`: the presentations of `𝕍^d`,
  of a constant space and of the cokernel of a monomorphism from a constant space into `𝕍^d`.
* `TauCeti.SympatheticVectorSpace.exists_presentation_cokernel_of_finrank_eq_one`: the cokernel of
  a nonzero map from a constant line into `𝕍^d` has a presentation of dimension `d` and height
  `-1`.

## Implementation notes

The constructions `ofIso`, `addConst`, `affine`, `const` and `cokernel` are exposed, so that their
`simps` projection lemmas, whose types identify the middle object and the end terms of the
constructed presentation, hold by definition downstream. Their short exactness fields are proved
by `by exact`, which lets these exposed definitions cite the private helper lemmas of this file.
The spaces `V₁` and `V₂` of a stabilized presentation are described by the lemmas
`TauCeti.SympatheticVectorSpace.BanachColmezPresentation.addConst_V₁` and
`TauCeti.SympatheticVectorSpace.BanachColmezPresentation.addConst_V₂`, which are not `simp`
lemmas, so that `simp` computes their dimensions with
`TauCeti.SympatheticVectorSpace.BanachColmezPresentation.finrank_V₁_addConst` and
`TauCeti.SympatheticVectorSpace.BanachColmezPresentation.finrank_V₂_addConst`.

## References

* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu 1 (2002), 331–439,
  §§5–6.
* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §3.1.1.
-/

public section

universe u v

open CategoryTheory Limits Module

namespace TauCeti.SympatheticVectorSpace

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NormedField C] [Algebra ℚ_[p] C]

/-- A **finite Banach–Colmez presentation** of a sympathetic Vector Space `W`: a Vector Space `Y`
with short exact sequences `0 → V₁ → Y → 𝕍^d → 0` and `0 → V₂ → Y → W → 0`, where `V₁` and `V₂`
are the constant Vector Spaces of finite-dimensional `ℚ_p`-vector spaces. Its dimension is `d` and
its height is `dim V₁ - dim V₂`. -/
structure BanachColmezPresentation (W : SympatheticVectorSpace.{u, v} p C) where
  /-- The middle Vector Space of the two sequences. -/
  Y : SympatheticVectorSpace.{u, v} p C
  /-- The dimension `d`: the first sequence ends in `𝕍^d`. -/
  dim : ℕ
  /-- The finite-dimensional space added in the first sequence. -/
  V₁ : ModuleCat.{v} ℚ_[p]
  /-- The finite-dimensional space removed in the second sequence. -/
  V₂ : ModuleCat.{v} ℚ_[p]
  [finite₁ : Module.Finite ℚ_[p] V₁]
  [finite₂ : Module.Finite ℚ_[p] V₂]
  /-- The inclusion of the constant Vector Space `V₁` into `Y`. -/
  ι₁ : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V₁ ⟶ Y
  /-- The projection of `Y` onto `𝕍^d`. -/
  π₁ : Y ⟶ affine p C dim
  /-- The inclusion of the constant Vector Space `V₂` into `Y`. -/
  ι₂ : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V₂ ⟶ Y
  /-- The projection of `Y` onto `W`. -/
  π₂ : Y ⟶ W
  ι₁_π₁ : ι₁ ≫ π₁ = 0
  ι₂_π₂ : ι₂ ≫ π₂ = 0
  /-- The sequence `0 → V₁ → Y → 𝕍^d → 0` is short exact. -/
  shortExact₁ : (ShortComplex.mk ι₁ π₁ ι₁_π₁).ShortExact
  /-- The sequence `0 → V₂ → Y → W → 0` is short exact. -/
  shortExact₂ : (ShortComplex.mk ι₂ π₂ ι₂_π₂).ShortExact

attribute [instance] BanachColmezPresentation.finite₁ BanachColmezPresentation.finite₂

attribute [reassoc (attr := simp)] BanachColmezPresentation.ι₁_π₁ BanachColmezPresentation.ι₂_π₂

/-- A sympathetic Vector Space is a **Banach–Colmez space** when it has a finite Banach–Colmez
presentation. -/
def IsBanachColmez (W : SympatheticVectorSpace.{u, v} p C) : Prop :=
  Nonempty (BanachColmezPresentation W)

/-- A sympathetic Vector Space is a Banach–Colmez space if and only if it has a finite
Banach–Colmez presentation. -/
theorem isBanachColmez_iff {W : SympatheticVectorSpace.{u, v} p C} :
    IsBanachColmez W ↔ Nonempty (BanachColmezPresentation W) :=
  Iff.rfl

namespace BanachColmezPresentation

variable {W W' : SympatheticVectorSpace.{u, v} p C}

/-- The **height** of a finite Banach–Colmez presentation: the dimension of the space added in the
first sequence minus that of the space removed in the second. -/
noncomputable def height (P : BanachColmezPresentation W) : ℤ :=
  finrank ℚ_[p] P.V₁ - finrank ℚ_[p] P.V₂

theorem height_def (P : BanachColmezPresentation W) :
    P.height = finrank ℚ_[p] P.V₁ - finrank ℚ_[p] P.V₂ :=
  (rfl)

/-- A presentation of `W` gives one of every Vector Space isomorphic to `W`, with the same
dimension and height. -/
@[expose, simps Y V₁ V₂ ι₁ π₁ ι₂ π₂]
noncomputable def ofIso (P : BanachColmezPresentation W) (e : W ≅ W') :
    BanachColmezPresentation W' where
  Y := P.Y
  dim := P.dim
  V₁ := P.V₁
  V₂ := P.V₂
  ι₁ := P.ι₁
  π₁ := P.π₁
  ι₂ := P.ι₂
  π₂ := P.π₂ ≫ e.hom
  ι₁_π₁ := P.ι₁_π₁
  ι₂_π₂ := by rw [← Category.assoc, P.ι₂_π₂, zero_comp]
  shortExact₁ := P.shortExact₁
  shortExact₂ := by
    refine ShortComplex.shortExact_of_iso ?_ P.shortExact₂
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)

@[simp]
theorem dim_ofIso (P : BanachColmezPresentation W) (e : W ≅ W') : (P.ofIso e).dim = P.dim :=
  (rfl)

@[simp]
theorem height_ofIso (P : BanachColmezPresentation W) (e : W ≅ W') :
    (P.ofIso e).height = P.height :=
  (rfl)

/-- Banach–Colmez spaces are closed under isomorphism. -/
theorem _root_.TauCeti.SympatheticVectorSpace.IsBanachColmez.of_iso (hW : IsBanachColmez W)
    (e : W ≅ W') : IsBanachColmez W' :=
  ⟨hW.some.ofIso e⟩

/-- The constant Vector Space of `V × U` is the direct sum of the constant Vector Spaces of `V`
and of `U`. -/
private noncomputable def constProdIso (V U : ModuleCat.{v} ℚ_[p]) :
    (Functor.const (SympatheticAlgebra.{u, v} p C)).obj (ModuleCat.of ℚ_[p] (V × U)) ≅
      (Functor.const _).obj V ⊞ (Functor.const _).obj U :=
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (Functor.const (SympatheticAlgebra.{u, v} p C) : ModuleCat.{v} ℚ_[p] ⥤ _)
  (Functor.const _).mapIso (ModuleCat.biprodIsoProd V U).symm ≪≫ (Functor.const _).mapBiprod V U

omit [Algebra ℚ_[p] C] in
@[reassoc (attr := simp)]
private theorem constProdIso_hom_fst (V U : ModuleCat.{v} ℚ_[p]) :
    (constProdIso (C := C) V U).hom ≫ biprod.fst =
      (Functor.const _).map (ModuleCat.ofHom (LinearMap.fst ℚ_[p] V U)) := by
  simp [constProdIso, ← Functor.map_comp]

omit [Algebra ℚ_[p] C] in
@[reassoc (attr := simp)]
private theorem constProdIso_hom_snd (V U : ModuleCat.{v} ℚ_[p]) :
    (constProdIso (C := C) V U).hom ≫ biprod.snd =
      (Functor.const _).map (ModuleCat.ofHom (LinearMap.snd ℚ_[p] V U)) := by
  simp [constProdIso, ← Functor.map_comp]

omit [Algebra ℚ_[p] C] in
/-- Adding a constant summand `U` to the first two terms of a short exact sequence starting with a
constant Vector Space `V` gives a short exact sequence starting with the constant Vector Space of
`V × U`. -/
private theorem shortExact_addConst {V U : ModuleCat.{v} ℚ_[p]}
    {X Z : SympatheticVectorSpace.{u, v} p C} {f : (Functor.const _).obj V ⟶ X} {g : X ⟶ Z}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) :
    (ShortComplex.mk
      (biprod.lift ((Functor.const _).map (ModuleCat.ofHom (LinearMap.fst ℚ_[p] V U)) ≫ f)
        ((Functor.const _).map (ModuleCat.ofHom (LinearMap.snd ℚ_[p] V U))))
      (biprod.fst ≫ g) (by simp [w])).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (h.biprod_map_id ((Functor.const _).obj U))
  exact ShortComplex.isoMk (constProdIso V U).symm (Iso.refl _) (Iso.refl _)
    (by rw [Iso.symm_hom, Iso.inv_comp_eq]; apply biprod.hom_ext <;> simp) (by simp)

/-- **Stabilization of a presentation.** Adding the same finite-dimensional `ℚ_p`-vector space `U`
to `Y`, `V₁` and `V₂` gives another presentation of `W`, with the same dimension and height. -/
@[expose, simps Y ι₁ π₁ ι₂ π₂]
noncomputable def addConst (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] : BanachColmezPresentation W where
  Y := P.Y ⊞ (Functor.const _).obj U
  dim := P.dim
  V₁ := ModuleCat.of ℚ_[p] (P.V₁ × U)
  V₂ := ModuleCat.of ℚ_[p] (P.V₂ × U)
  ι₁ := biprod.lift ((Functor.const _).map (ModuleCat.ofHom (LinearMap.fst ℚ_[p] P.V₁ U)) ≫ P.ι₁)
    ((Functor.const _).map (ModuleCat.ofHom (LinearMap.snd ℚ_[p] P.V₁ U)))
  π₁ := biprod.fst ≫ P.π₁
  ι₂ := biprod.lift ((Functor.const _).map (ModuleCat.ofHom (LinearMap.fst ℚ_[p] P.V₂ U)) ≫ P.ι₂)
    ((Functor.const _).map (ModuleCat.ofHom (LinearMap.snd ℚ_[p] P.V₂ U)))
  π₂ := biprod.fst ≫ P.π₂
  ι₁_π₁ := by simp
  ι₂_π₂ := by simp
  shortExact₁ := by exact shortExact_addConst P.shortExact₁
  shortExact₂ := by exact shortExact_addConst P.shortExact₂

@[simp]
theorem dim_addConst (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] : (P.addConst U).dim = P.dim :=
  (rfl)

/-- The space added in the first sequence of a stabilized presentation. It is not a `simp` lemma:
`simp` computes the dimension of this space with
`TauCeti.SympatheticVectorSpace.BanachColmezPresentation.finrank_V₁_addConst` instead. -/
theorem addConst_V₁ (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] : (P.addConst U).V₁ = ModuleCat.of ℚ_[p] (P.V₁ × U) :=
  (rfl)

/-- The space removed in the second sequence of a stabilized presentation. It is not a `simp`
lemma: `simp` computes the dimension of this space with
`TauCeti.SympatheticVectorSpace.BanachColmezPresentation.finrank_V₂_addConst` instead. -/
theorem addConst_V₂ (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] : (P.addConst U).V₂ = ModuleCat.of ℚ_[p] (P.V₂ × U) :=
  (rfl)

@[simp]
theorem finrank_V₁_addConst (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] :
    finrank ℚ_[p] (P.addConst U).V₁ = finrank ℚ_[p] P.V₁ + finrank ℚ_[p] U :=
  finrank_prod

@[simp]
theorem finrank_V₂_addConst (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] :
    finrank ℚ_[p] (P.addConst U).V₂ = finrank ℚ_[p] P.V₂ + finrank ℚ_[p] U :=
  finrank_prod

/-- Stabilizing a presentation by a finite-dimensional space keeps its height. -/
@[simp]
theorem height_addConst (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] : (P.addConst U).height = P.height := by
  rw [height_def, height_def, finrank_V₁_addConst, finrank_V₂_addConst]
  push_cast
  ring

omit [Algebra ℚ_[p] C] in
/-- The sequence `0 → 0 → X → X → 0`, the first term the constant Vector Space of the zero space,
is short exact. -/
private theorem shortExact_zero_id (X : SympatheticVectorSpace.{u, v} p C) :
    (ShortComplex.mk (0 : (Functor.const _).obj (ModuleCat.of ℚ_[p] PUnit) ⟶ X) (𝟙 X)
      (by simp)).ShortExact :=
  (ShortComplex.Splitting.ofIsZeroOfIsIso _
    (Functor.isZero _ fun _ ↦ ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ_[p] PUnit))
    inferInstance).shortExact

variable (p C) in
/-- **The tautological presentation of `𝕍^d`**, with `Y = 𝕍^d` and both constant terms zero. Its
Dimension is `(d, 0)`. -/
@[expose, simps Y V₁ V₂ ι₁ π₁ ι₂ π₂]
noncomputable def affine (d : ℕ) :
    BanachColmezPresentation (SympatheticVectorSpace.affine.{u, v} p C d) where
  Y := SympatheticVectorSpace.affine p C d
  dim := d
  V₁ := ModuleCat.of ℚ_[p] PUnit
  V₂ := ModuleCat.of ℚ_[p] PUnit
  ι₁ := 0
  π₁ := 𝟙 _
  ι₂ := 0
  π₂ := 𝟙 _
  ι₁_π₁ := by simp
  ι₂_π₂ := by simp
  shortExact₁ := by exact shortExact_zero_id _
  shortExact₂ := by exact shortExact_zero_id _

@[simp]
theorem dim_affine (d : ℕ) : (affine.{u, v} p C d).dim = d :=
  (rfl)

@[simp]
theorem height_affine (d : ℕ) : (affine.{u, v} p C d).height = 0 := by
  simp [height_def, affine, finrank_zero_of_subsingleton]

/-- **The presentation of a constant Vector Space**: `0 → V → V → 𝕍^0 → 0` and
`0 → 0 → V → V → 0`. For `V` of dimension `h` this presentation has Dimension `(0, h)`. -/
@[expose, simps Y V₁ V₂ ι₁ π₁ ι₂ π₂]
noncomputable def const (V : ModuleCat.{v} ℚ_[p]) [Module.Finite ℚ_[p] V] :
    BanachColmezPresentation ((Functor.const (SympatheticAlgebra.{u, v} p C)).obj V) where
  Y := (Functor.const _).obj V
  dim := 0
  V₁ := V
  V₂ := ModuleCat.of ℚ_[p] PUnit
  ι₁ := 𝟙 _
  π₁ := 0
  ι₂ := 0
  π₂ := 𝟙 _
  ι₁_π₁ := by simp
  ι₂_π₂ := by simp
  shortExact₁ := (ShortComplex.Splitting.ofIsIsoOfIsZero _ inferInstance
    (isZero_affine_zero p C)).shortExact
  shortExact₂ := by exact shortExact_zero_id _

@[simp]
theorem dim_const (V : ModuleCat.{v} ℚ_[p]) [Module.Finite ℚ_[p] V] :
    (const (C := C) V).dim = 0 :=
  (rfl)

@[simp]
theorem height_const (V : ModuleCat.{v} ℚ_[p]) [Module.Finite ℚ_[p] V] :
    (const (C := C) V).height = finrank ℚ_[p] V := by
  simp [height_def, const, finrank_zero_of_subsingleton]

/-- **The presentation of a cokernel**: for a monomorphism `f` from the constant Vector Space of a
finite-dimensional `V` into `𝕍^d`, the tautological first sequence and `0 → V → 𝕍^d → coker f → 0`.
This presentation has Dimension `(d, -dim V)`. -/
@[expose, simps Y V₁ V₂ ι₁ π₁ ι₂ π₂]
noncomputable def cokernel {d : ℕ} {V : ModuleCat.{v} ℚ_[p]} [Module.Finite ℚ_[p] V]
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    [Mono f] : BanachColmezPresentation (Limits.cokernel f) where
  Y := SympatheticVectorSpace.affine p C d
  dim := d
  V₁ := ModuleCat.of ℚ_[p] PUnit
  V₂ := V
  ι₁ := 0
  π₁ := 𝟙 _
  ι₂ := f
  π₂ := cokernel.π f
  ι₁_π₁ := by simp
  ι₂_π₂ := cokernel.condition f
  shortExact₁ := by exact shortExact_zero_id _
  shortExact₂ := by exact cokernelSequence_shortExact f

@[simp]
theorem dim_cokernel {d : ℕ} {V : ModuleCat.{v} ℚ_[p]} [Module.Finite ℚ_[p] V]
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    [Mono f] : (cokernel f).dim = d :=
  (rfl)

@[simp]
theorem height_cokernel {d : ℕ} {V : ModuleCat.{v} ℚ_[p]} [Module.Finite ℚ_[p] V]
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    [Mono f] : (cokernel f).height = -finrank ℚ_[p] V := by
  simp [height_def, cokernel, finrank_zero_of_subsingleton]

end BanachColmezPresentation

namespace IsBanachColmez

variable (p C) in
/-- `𝕍^d` is a Banach–Colmez space. -/
theorem affine (d : ℕ) : IsBanachColmez (SympatheticVectorSpace.affine.{u, v} p C d) :=
  ⟨BanachColmezPresentation.affine p C d⟩

/-- The constant Vector Space of a finite-dimensional `ℚ_p`-vector space is a Banach–Colmez
space. -/
theorem const (V : ModuleCat.{v} ℚ_[p]) [Module.Finite ℚ_[p] V] :
    IsBanachColmez ((Functor.const (SympatheticAlgebra.{u, v} p C)).obj V) :=
  ⟨BanachColmezPresentation.const V⟩

/-- The cokernel of a monomorphism from a finite-dimensional constant Vector Space into `𝕍^d` is a
Banach–Colmez space. -/
theorem cokernel {d : ℕ} {V : ModuleCat.{v} ℚ_[p]} [Module.Finite ℚ_[p] V]
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    [Mono f] : IsBanachColmez (Limits.cokernel f) :=
  ⟨BanachColmezPresentation.cokernel f⟩

end IsBanachColmez

/-- **The cokernel of a nonzero map from a constant line into `𝕍^d`** has a finite Banach–Colmez
presentation of dimension `d` and height `-1`. For `d = 1` this is the Banach–Colmez space
`𝕍^1 / ℚ_p`, presented with Dimension `(1, -1)`. -/
theorem exists_presentation_cokernel_of_finrank_eq_one {d : ℕ} {V : ModuleCat.{v} ℚ_[p]}
    (hV : finrank ℚ_[p] V = 1)
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    (hf : f ≠ 0) :
    ∃ P : BanachColmezPresentation (Limits.cokernel f), P.dim = d ∧ P.height = -1 := by
  have : Module.Finite ℚ_[p] V := Module.finite_of_finrank_eq_succ hV
  have := mono_of_finrank_eq_one hV f hf
  exact ⟨BanachColmezPresentation.cokernel f, rfl, by simp [hV]⟩

end TauCeti.SympatheticVectorSpace
