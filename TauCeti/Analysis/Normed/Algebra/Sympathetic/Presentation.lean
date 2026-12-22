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
import Mathlib.RingTheory.SimpleModule.Rank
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
presentation assigns to `W` its *Dimension* `(dim W, ht W) = (d, dim V₁ - dim V₂)`. The integer `d`
counts the copies of the affine line, and the height counts the `ℚ_p`-lines added in the first
sequence minus those removed in the second. That these two integers do not depend on the chosen
presentation is the Dimension theorem of Colmez, proved with the abelian structure of the category
of Banach–Colmez spaces; here they are attached to a presentation.

This file sets up presentations (`TauCeti.SympatheticVectorSpace.BanachColmezPresentation`) and
the predicate `TauCeti.SympatheticVectorSpace.IsBanachColmez`, transports presentations along
isomorphisms, and stabilizes them: adding the same finite-dimensional space `U` to `Y`, `V₁` and
`V₂` gives a presentation of the same space with the same dimension and height. It also gives the
basic presentations:

* `𝕍^d` has the tautological presentation, of Dimension `(d, 0)`;
* the constant Vector Space of a `ℚ_p`-vector space of dimension `h` has Dimension `(0, h)`;
* the cokernel of a monomorphism from a constant Vector Space `V` into `𝕍^d` has Dimension
  `(d, -dim V)`. A nonzero map from a constant line into `𝕍^d` is a monomorphism, since a value
  that is nonzero over one sympathetic algebra stays nonzero over every other one (transport it
  through a `C`-valued point and the structure map). So `𝕍^1 / ℚ_p` has Dimension `(1, -1)`.

## Main definitions

* `TauCeti.SympatheticVectorSpace.BanachColmezPresentation W`: a finite Banach–Colmez
  presentation of `W`, with its dimension `dim` and its height
  `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.height`.
* `TauCeti.SympatheticVectorSpace.IsBanachColmez W`: `W` has a finite Banach–Colmez presentation.
* `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.addConst`: the presentation stabilized
  by a finite-dimensional space.

## Main results

* `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.height_addConst`: stabilization keeps
  the height.
* `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.affine`,
  `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.const`,
  `TauCeti.SympatheticVectorSpace.BanachColmezPresentation.cokernel`: the presentations of `𝕍^d`,
  of a constant space and of the cokernel of a monomorphism from a constant space into `𝕍^d`.
* `TauCeti.SympatheticVectorSpace.mono_of_finrank_eq_one`: a nonzero map from a constant line into
  `𝕍^d` is a monomorphism.
* `TauCeti.SympatheticVectorSpace.exists_presentation_cokernel_of_finrank_eq_one`: its cokernel has
  a presentation of dimension `d` and height `-1`.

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

/-- A sympathetic Vector Space is a **Banach–Colmez space** when it has a finite Banach–Colmez
presentation. -/
def IsBanachColmez (W : SympatheticVectorSpace.{u, v} p C) : Prop :=
  Nonempty (BanachColmezPresentation W)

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
/-- Adding a constant summand `U` to the first two terms of a short exact sequence starting with a
constant Vector Space `V` gives a short exact sequence starting with the constant Vector Space of
`V × U`. -/
private theorem shortExact_addConst {V U : ModuleCat.{v} ℚ_[p]}
    {X Z : SympatheticVectorSpace.{u, v} p C} {f : (Functor.const _).obj V ⟶ X} {g : X ⟶ Z}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) :
    (ShortComplex.mk ((constProdIso V U).hom ≫ biprod.map f (𝟙 _)) (biprod.fst ≫ g)
      (by ext; simp [w])).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (h.biprod_map_id ((Functor.const _).obj U))
  exact ShortComplex.isoMk (constProdIso V U).symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)

/-- **Stabilization of a presentation.** Adding the same finite-dimensional `ℚ_p`-vector space `U`
to `Y`, `V₁` and `V₂` gives another presentation of `W`, with the same dimension and height. -/
noncomputable def addConst (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] : BanachColmezPresentation W where
  Y := P.Y ⊞ (Functor.const _).obj U
  dim := P.dim
  V₁ := ModuleCat.of ℚ_[p] (P.V₁ × U)
  V₂ := ModuleCat.of ℚ_[p] (P.V₂ × U)
  ι₁ := (constProdIso P.V₁ U).hom ≫ biprod.map P.ι₁ (𝟙 _)
  π₁ := biprod.fst ≫ P.π₁
  ι₂ := (constProdIso P.V₂ U).hom ≫ biprod.map P.ι₂ (𝟙 _)
  π₂ := biprod.fst ≫ P.π₂
  ι₁_π₁ := by ext; simp [P.ι₁_π₁]
  ι₂_π₂ := by ext; simp [P.ι₂_π₂]
  shortExact₁ := shortExact_addConst P.shortExact₁
  shortExact₂ := shortExact_addConst P.shortExact₂

@[simp]
theorem dim_addConst (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] : (P.addConst U).dim = P.dim :=
  (rfl)

theorem finrank_V₁_addConst (P : BanachColmezPresentation W) (U : ModuleCat.{v} ℚ_[p])
    [Module.Finite ℚ_[p] U] :
    finrank ℚ_[p] (P.addConst U).V₁ = finrank ℚ_[p] P.V₁ + finrank ℚ_[p] U :=
  finrank_prod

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
  ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_mono _ rfl).2 inferInstance)
    ((Functor.isZero _ fun _ ↦ ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ_[p] PUnit)).mono _)
    inferInstance

variable (p C) in
/-- **The tautological presentation of `𝕍^d`**, with `Y = 𝕍^d` and both constant terms zero. Its
Dimension is `(d, 0)`. -/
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
  shortExact₁ := shortExact_zero_id _
  shortExact₂ := shortExact_zero_id _

@[simp]
theorem dim_affine (d : ℕ) : (affine.{u, v} p C d).dim = d :=
  (rfl)

@[simp]
theorem height_affine (d : ℕ) : (affine.{u, v} p C d).height = 0 := by
  simp [height_def, affine, finrank_zero_of_subsingleton]

/-- **The presentation of a constant Vector Space**: `0 → V → V → 𝕍^0 → 0` and
`0 → 0 → V → V → 0`. A space of dimension `h` has Dimension `(0, h)`. -/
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
  shortExact₁ := ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_epi _ rfl).2 inferInstance)
    inferInstance ((isZero_affine_zero p C).epi _)
  shortExact₂ := shortExact_zero_id _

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
Its Dimension is `(d, -dim V)`. -/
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
  shortExact₁ := shortExact_zero_id _
  shortExact₂ := cokernelSequence_shortExact f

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

/-- A natural map from a constant Vector Space into `𝕍^d` that does not vanish at a vector `x` over
one sympathetic algebra does not vanish at `x` over any sympathetic algebra. -/
theorem app_ne_zero_of_app_ne_zero {d : ℕ} {V : ModuleCat.{v} ℚ_[p]}
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    {Λ₀ : SympatheticAlgebra.{u, v} p C} {x : V} (hx : (f.app Λ₀).hom x ≠ 0)
    (Λ : SympatheticAlgebra.{u, v} p C) : (f.app Λ).hom x ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ((f.app Λ₀).hom x : Fin d → Λ₀) i ≠ 0 :=
    not_forall.mp fun h ↦ hx (funext h)
  obtain ⟨φ, hφ⟩ := Λ₀.isSympathetic.exists_apply_ne_zero _ hi
  have : Nontrivial Λ := Λ.isSympathetic.nontrivial
  -- The continuous algebra map `Λ₀ → C → Λ` through the point `φ` and the structure map.
  let u : Λ₀ ⟶ Λ := SympatheticAlgebra.ofHom
    ((⟨Algebra.ofId C Λ, continuous_algebraMap C Λ⟩ : C →A[C] Λ).comp φ)
  have hnat :
      (f.app Λ).hom x = ((SympatheticVectorSpace.affine p C d).map u).hom ((f.app Λ₀).hom x) := by
    have hn := f.naturality u
    dsimp at hn
    rw [Category.id_comp] at hn
    exact congrArg (fun g ↦ g.hom x) hn
  intro h
  have h0 : u.hom (((f.app Λ₀).hom x : Fin d → Λ₀) i) = 0 := by
    refine (affine_map_apply d u ((f.app Λ₀).hom x) i).symm.trans ?_
    rw [← hnat]
    exact congrFun (h : ((f.app Λ).hom x : Fin d → Λ) = 0) i
  exact hφ ((algebraMap C Λ).injective (by simpa [u] using h0))

/-- **A nonzero map from a constant line into `𝕍^d` is a monomorphism.** -/
theorem mono_of_finrank_eq_one {d : ℕ} {V : ModuleCat.{v} ℚ_[p]} (hV : finrank ℚ_[p] V = 1)
    (f : (Functor.const (SympatheticAlgebra.{u, v} p C)).obj V ⟶
      SympatheticVectorSpace.affine p C d)
    (hf : f ≠ 0) : Mono f := by
  have : IsSimpleModule ℚ_[p] V := isSimpleModule_iff_finrank_eq_one.mpr hV
  obtain ⟨Λ₀, x, hx⟩ : ∃ Λ₀ x, (f.app Λ₀).hom x ≠ 0 := by
    by_contra! h
    exact hf (NatTrans.ext (funext fun Λ ↦ ModuleCat.hom_ext (LinearMap.ext (h Λ))))
  have (Λ : SympatheticAlgebra.{u, v} p C) : Mono (f.app Λ) := by
    refine (ModuleCat.mono_iff_injective _).mpr
      ((LinearMap.injective_or_eq_zero (M := V) (f.app Λ).hom).resolve_right fun h ↦ ?_)
    exact app_ne_zero_of_app_ne_zero f hx Λ (by rw [h, LinearMap.zero_apply])
  exact NatTrans.mono_of_mono_app f

/-- **The cokernel of a nonzero map from a constant line into `𝕍^d`** has a finite Banach–Colmez
presentation of dimension `d` and height `-1`. For `d = 1` this is the Banach–Colmez space
`𝕍^1 / ℚ_p`, of Dimension `(1, -1)`. -/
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
