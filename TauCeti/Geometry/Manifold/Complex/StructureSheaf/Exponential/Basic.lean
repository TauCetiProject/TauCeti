/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Topology.Sheaves.LocallySurjective
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.AddCommGrp
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Units
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.Analysis.Complex.CoveringMap
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic.Manifold
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Sheaves.Exact

/-!
# The exponential sequence of a complex manifold

Let `X` be a complex manifold with structure sheaf `𝒪`, and let `𝒪ˣ` be the sheaf of nowhere
vanishing holomorphic functions. This file constructs the *exponential sequence*

`0 ⟶ ℤ_X ⟶ 𝒪 ⟶ 𝒪ˣ ⟶ 0`,  `f ↦ exp(2πif)`,

where `ℤ_X` is the sheaf of locally constant integer-valued functions, and proves that it is a short
exact sequence of sheaves of abelian groups. Its long exact cohomology sequence relates `H¹(X, 𝒪ˣ)`
to `H²(X, ℤ_X)` through the connecting map.

* The map `𝒪 ⟶ 𝒪ˣ` is **locally surjective**: a nowhere vanishing holomorphic function has a
  holomorphic logarithm near every point, because `z ↦ exp(2πiz)` is a local biholomorphism from `ℂ`
  onto `ℂˣ`. The logarithm exists on all of `U` if `U` is simply connected, because
  `z ↦ exp(2πiz)` is a covering map, but not in general: the coordinate function on `ℂˣ` has none.
* Its **kernel** consists of the holomorphic functions with integer values, which are locally
  constant by continuity.

Exactness is also stated on stalks. On a compact complex manifold holomorphic functions are locally
constant, so `𝒪(X) ⟶ 𝒪(X)ˣ` is surjective and `H¹(X, ℤ_X) ⟶ H¹(X, 𝒪)` is injective.

The connecting maps `Hⁿ(X, 𝒪ˣ) ⟶ Hⁿ⁺¹(X, ℤ_X)` are `CategoryTheory.Sheaf.H.δ` of
`TauCeti.holomorphicAddCommGrpSheaf.exponentialShortComplex_shortExact`, and the exactness of the
long sequence is given by `CategoryTheory.Sheaf.H.exact_map_map`,
`CategoryTheory.Sheaf.H.exact_map_δ` and `CategoryTheory.Sheaf.H.exact_δ_map`. Functoriality in `X`
is in `TauCeti.Geometry.Manifold.Complex.StructureSheaf.Exponential.Pullback`.

The structure sheaf `TauCeti.holomorphicAddCommGrpSheaf I X` as a sheaf of abelian groups and the
inclusion `TauCeti.holomorphicAddCommGrpSheaf.ofLocallyConstant I X : ℤ_X ⟶ 𝒪` are defined in
`TauCeti.Geometry.Manifold.Complex.StructureSheaf.AddCommGrp`.

## Main definitions

* `TauCeti.holomorphicAddCommGrpSheaf.expTwoPiIMul I X`: the morphism `𝒪 ⟶ 𝒪ˣ`, `f ↦ exp(2πif)`.
* `TauCeti.holomorphicAddCommGrpSheaf.exponentialShortComplex I X`: the exponential sequence.

## Main results

* `TauCeti.holomorphicAddCommGrpSheaf.isLocallySurjective_expTwoPiIMul`,
  `expTwoPiIMul_app_surjective`, `expTwoPiIMul_app_surjective_of_compactSpace`: holomorphic
  logarithms exist locally, over simply connected open sets, and over compact open sets.
* `TauCeti.holomorphicAddCommGrpSheaf.expTwoPiIMul_app_eq_zero_iff`: the kernel of `expTwoPiIMul`.
* `TauCeti.holomorphicAddCommGrpSheaf.exponentialShortComplex_shortExact`: the exponential sequence
  is short exact.
* `TauCeti.holomorphicAddCommGrpSheaf.exact_stalkFunctor_map_ofLocallyConstant_expTwoPiIMul`,
  `stalkFunctor_map_expTwoPiIMul_surjective`: it is exact on stalks, together with
  `TauCeti.holomorphicAddCommGrpSheaf.stalkFunctor_map_ofLocallyConstant_injective`.
* `TauCeti.holomorphicAddCommGrpSheaf.map_ofLocallyConstant_one_injective`: on a compact complex
  manifold `H¹(X, ℤ_X) ⟶ H¹(X, 𝒪)` is injective.

The construction parallels the smooth exponential sequence in
`TauCeti.Geometry.Manifold.Sheaf.Smooth.Exponential`.

## References

* P. Griffiths, J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §3 and
  Chapter 1, §1.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§6 and 15.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

namespace holomorphicAddCommGrpSheaf

open holomorphicStructureSheaf

/-- The homomorphism `𝒪(U) → 𝒪(U)ˣ`, `f ↦ exp(2πif)`, over an open set `U`. -/
def expTwoPiIMulAddHom (U : Opens X) : (holomorphicStructureSheafModules I X).obj.obj (op U) →+
    Additive ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ :=
  .mk' (fun f ↦ .ofMul <| unitsLift I X U ⟨fun x ↦ (expTwoPiIMulHom (f x)).toMul,
      isLocalDiffeomorph_expTwoPiIMulHom.contMDiff.comp
        (holomorphicStructureSheafModules.contMDiff f)⟩)
    fun f g ↦ congrArg Additive.ofMul <|
      (congrArg (unitsLift I X U) <| ContMDiffMap.ext fun x ↦
        congrArg Additive.toMul <| (congrArg expTwoPiIMulHom
          (holomorphicStructureSheafModules.add_apply f g x)).trans (map_add _ _ _)).trans
      (map_mul _ _ _)

variable {I X}

/-- The value of `expTwoPiIMulAddHom I X U f` at `x` is `exp(2πif(x))`. -/
@[simp]
theorem expTwoPiIMulAddHom_apply_apply {U : Opens X}
    (f : (holomorphicStructureSheafModules I X).obj.obj (op U)) (x : U) :
    toFun I X (op U) (expTwoPiIMulAddHom I X U f).toMul.val x =
      Complex.exp (2 * π * Complex.I * f x) := by
  rw [expTwoPiIMulAddHom, AddMonoidHom.mk'_apply, toMul_ofMul]
  exact (val_unitsLift_apply _ x).trans
    (congrArg (fun u ↦ (u.toMul : ℂ)) (expTwoPiIMulHom_apply (f x)))

variable (I X)

/-- **The exponential map** `𝒪 ⟶ 𝒪ˣ`, `f ↦ exp(2πif)`, as a morphism of sheaves of abelian
groups. -/
def expTwoPiIMul : holomorphicAddCommGrpSheaf I X ⟶ holomorphicUnitsSheaf I X where
  hom :=
    { app U := AddCommGrpCat.ofHom (expTwoPiIMulAddHom I X U.unop)
      naturality U V i := AddCommGrpCat.ext fun f ↦
        Additive.toMul.injective <| Units.ext <| ext fun x ↦ by
          -- The restriction maps of `𝒪` and `𝒪ˣ` unfold to those of the sheaves of modules and of
          -- rings, through `forget₂` and `Sheaf.additiveUnitsFunctor`, which `rw` does not see.
          refine (expTwoPiIMulAddHom_apply_apply _ x).trans ?_
          refine Eq.trans ?_ (map_apply i (expTwoPiIMulAddHom I X U.unop f).toMul.val x).symm
          rw [expTwoPiIMulAddHom_apply_apply]
          exact congrArg (fun z ↦ Complex.exp (2 * π * Complex.I * z))
            (holomorphicStructureSheafModules.map_apply _ _ i f x) }

/-- Over an open set `U`, the morphism `expTwoPiIMul I X` is `expTwoPiIMulAddHom I X U`. -/
@[simp]
theorem expTwoPiIMul_app (U : (Opens (TopCat.of X))ᵒᵖ) :
    (expTwoPiIMul I X).hom.app U = AddCommGrpCat.ofHom (expTwoPiIMulAddHom I X U.unop) :=
  (rfl)

variable {I X}

/-- The value of the unit `exp(2πif)` at `x`. Not a simp lemma: `simp` rewrites the type of the
section on its left-hand side first, so use it with `rw` or as a term. -/
theorem expTwoPiIMul_app_apply {U : Opens X}
    (f : (holomorphicStructureSheafModules I X).obj.obj (op U)) (x : U) :
    toFun I X (op U) ((@Additive.toMul ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ)
      ((expTwoPiIMul I X).hom.app (op U) f)).val x = Complex.exp (2 * π * Complex.I * f x) :=
  -- `(expTwoPiIMul I X).hom.app (op U)` is `expTwoPiIMulAddHom I X U` by definition.
  expTwoPiIMulAddHom_apply_apply f x

/-- The section `f` is a logarithm of the unit `g` exactly when `exp(2πif(x)) = g(x)` for all
`x`. -/
theorem expTwoPiIMul_app_eq_iff {U : Opens X}
    (f : (holomorphicStructureSheafModules I X).obj.obj (op U))
    (g : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ) :
    (expTwoPiIMul I X).hom.app (op U) f = Additive.ofMul g ↔
      ∀ x, Complex.exp (2 * π * Complex.I * f x) = toFun I X (op U) g.val x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ Additive.toMul.injective <| Units.ext <| ext fun x ↦
    (expTwoPiIMul_app_apply f x).trans (h x)⟩
  rw [← expTwoPiIMul_app_apply, h, toMul_ofMul]

/-- A holomorphic function lies in the kernel of the exponential map exactly when its values are
integers. -/
theorem expTwoPiIMul_app_eq_zero_iff_forall_exists_int {U : Opens X}
    (f : (holomorphicStructureSheafModules I X).obj.obj (op U)) :
    (expTwoPiIMul I X).hom.app (op U) f = 0 ↔ ∀ x, ∃ n : ℤ, f x = n := by
  -- The zero of the sections of `𝒪ˣ`, written additively, is `Additive.ofMul 1` by definition.
  refine (expTwoPiIMul_app_eq_iff f 1).trans <| forall_congr' fun x ↦ ?_
  rw [Units.val_one, holomorphicStructureSheaf.one_apply, Complex.exp_two_pi_mul_I_mul_eq_one_iff]

/-- **The kernel of the exponential map** consists of the locally constant integer-valued
functions. -/
theorem expTwoPiIMul_app_eq_zero_iff {U : Opens X}
    (f : (holomorphicStructureSheafModules I X).obj.obj (op U)) :
    (expTwoPiIMul I X).hom.app (op U) f = 0 ↔ ∃ n : LocallyConstant U ℤ, ∀ x, f x = n x := by
  rw [expTwoPiIMul_app_eq_zero_iff_forall_exists_int]
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ x ↦ ⟨n x, hn x⟩⟩
  choose n hn using h
  refine ⟨⟨n, (IsLocallyConstant.iff_continuous n).2 <|
    Complex.isClosedEmbedding_intCast.isInducing.continuous_iff.2 ?_⟩, hn⟩
  exact (holomorphicStructureSheafModules.contMDiff f).continuous.congr hn

/-- `expTwoPiIMul_app_eq_iff` in terms of the maps to `ℂˣ`, for which logarithms are
constructed. -/
private theorem expTwoPiIMul_app_eq_of_forall {U : Opens X}
    (f : (holomorphicStructureSheafModules I X).obj.obj (op U))
    (g : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ)
    (h : ∀ x, (expTwoPiIMulHom (f x)).toMul = (unitsLift I X U).symm g x) :
    (expTwoPiIMul I X).hom.app (op U) f = Additive.ofMul g :=
  (expTwoPiIMul_app_eq_iff f g).2 fun x ↦ (congrArg (fun u ↦ (u.toMul : ℂ))
    (expTwoPiIMulHom_apply (f x))).symm.trans
      ((congrArg Units.val (h x)).trans (val_unitsLift_symm_apply g x))

/-- **Local holomorphic logarithms.** Every nowhere vanishing holomorphic function is near every
point of its domain of the form `exp(2πif)` with `f` holomorphic. -/
theorem isLocallySurjective_expTwoPiIMul :
    TopCat.Presheaf.IsLocallySurjective (expTwoPiIMul I X).hom := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hx
  let g := (unitsLift I X U).symm t.toMul
  obtain ⟨z, hz⟩ := surjective_expTwoPiIMulHom (.ofMul (g ⟨x, hx⟩))
  have hψ := isLocalDiffeomorph_expTwoPiIMulHom (n := ω) z
  let W : Opens X := ⟨Subtype.val '' (g ⁻¹' hψ.localInverse.source),
    U.isOpen.isOpenMap_subtypeVal _
      (hψ.localInverse_open_source.preimage g.contMDiff.continuous)⟩
  have hWU : W ≤ U := Subtype.coe_image_subset _ _
  have hmem (y : W) : g (Opens.inclusion hWU y) ∈ hψ.localInverse.source := by
    obtain ⟨w, hw, hwy⟩ := y.property
    have hyw : Opens.inclusion hWU y = w := Subtype.ext hwy.symm
    rwa [hyw]
  have hxW : x ∈ W := ⟨⟨x, hx⟩, by
    have := hψ.localInverse_mem_source
    rwa [hz, toMul_ofMul] at this, rfl⟩
  refine ⟨W, hWU, ⟨holomorphicStructureSheafModules.ofContMDiff _
    (hψ.contMDiffOn_localInverse.comp_contMDiff
      (g.contMDiff.comp (contMDiff_inclusion hWU)) hmem), ?_⟩, hxW⟩
  refine (expTwoPiIMul_app_eq_of_forall _ _ fun y ↦ ?_).trans
    (Sheaf.additiveUnitsFunctor_obj_map_apply _ _ (homOfLE hWU).op t).symm
  rw [holomorphicStructureSheafModules.ofContMDiff_apply]
  refine (hψ.localInverse_right_inv (hmem y)).trans (Units.ext ?_)
  -- The value of the restricted unit is the restriction of `t.toMul.val`, by definition of
  -- `Units.map`, so `map_apply` computes it.
  exact (val_unitsLift_symm_apply t.toMul _).trans <|
    ((val_unitsLift_symm_apply _ y).trans (map_apply (homOfLE hWU).op t.toMul.val y)).symm

/-- **Holomorphic logarithms over simply connected open sets.** Every nowhere vanishing holomorphic
function on a simply connected open set `U` is `exp(2πif)` for a holomorphic function `f` on
`U`. -/
theorem expTwoPiIMul_app_surjective {U : Opens X} [SimplyConnectedSpace U] :
    Function.Surjective ((expTwoPiIMul I X).hom.app (op U)) := by
  intro t
  have := I.locallyPathConnectedSpace_of_chartedSpace U
  let g := (unitsLift I X U).symm t.toMul
  obtain ⟨x₀⟩ := (inferInstance : Nonempty U)
  obtain ⟨z, hz⟩ := surjective_expTwoPiIMulHom (.ofMul (g x₀))
  obtain ⟨f, hf, hfg, -⟩ := isCoveringMap_expTwoPiIMulHom.exists_contMDiff_lift
    isLocalDiffeomorph_expTwoPiIMulHom g.contMDiff x₀ (congrArg Additive.toMul hz)
  refine ⟨holomorphicStructureSheafModules.ofContMDiff f hf,
    expTwoPiIMul_app_eq_of_forall _ t.toMul fun x ↦ ?_⟩
  rw [holomorphicStructureSheafModules.ofContMDiff_apply]
  exact congrFun hfg x

variable (I X)

/-- The composite `ℤ_X ⟶ 𝒪 ⟶ 𝒪ˣ` is zero: `exp(2πin) = 1` for integers `n`. -/
@[reassoc (attr := simp)]
theorem ofLocallyConstant_comp_expTwoPiIMul : ofLocallyConstant I X ≫ expTwoPiIMul I X = 0 := by
  ext U : 3
  -- By definition, the component of the composite over `U` is the composite of the components.
  exact AddCommGrpCat.ext fun n ↦
    (expTwoPiIMul_app_eq_zero_iff ((ofLocallyConstant I X).hom.app U n)).2
      ⟨n, ofLocallyConstant_app_apply (U := U.unop) n⟩

/-- **The exponential sequence** `ℤ_X ⟶ 𝒪 ⟶ 𝒪ˣ`, `f ↦ exp(2πif)`, of a complex manifold `X`. -/
@[expose, simps]
def exponentialShortComplex : ShortComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of X)) :=
  ShortComplex.mk (ofLocallyConstant I X) (expTwoPiIMul I X)
    (ofLocallyConstant_comp_expTwoPiIMul I X)

/-- The exponential map `𝒪 ⟶ 𝒪ˣ` is an epimorphism of sheaves. -/
instance epi_expTwoPiIMul : Epi (expTwoPiIMul I X) :=
  (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat _).1 isLocallySurjective_expTwoPiIMul

/-- The exponential sequence is exact at `𝒪`. -/
theorem exponentialShortComplex_exact : (exponentialShortComplex I X).Exact := by
  refine TopCat.Sheaf.exact_of_isBasis (B := Set.univ)
    (Opens.isBasis_iff_nbhd.2 fun {U _} hx ↦ ⟨U, trivial, hx, le_rfl⟩) fun U _ f hf ↦ ?_
  obtain ⟨n, hn⟩ := (expTwoPiIMul_app_eq_zero_iff f).1 hf
  exact ⟨n, holomorphicStructureSheafModules.ext fun x ↦
    (ofLocallyConstant_app_apply n x).trans (hn x).symm⟩

/-- **The exponential sequence** `0 ⟶ ℤ_X ⟶ 𝒪 ⟶ 𝒪ˣ ⟶ 0` is a short exact sequence of sheaves of
abelian groups. -/
theorem exponentialShortComplex_shortExact : (exponentialShortComplex I X).ShortExact where
  exact := exponentialShortComplex_exact I X
  mono_f := mono_ofLocallyConstant I X
  epi_g := epi_expTwoPiIMul I X

/-- **Exactness on stalks at `𝒪`.** The germ of `exp(2πif)` at `x` is trivial exactly when the germ
of `f` at `x` is that of a locally constant integer-valued function. -/
theorem exact_stalkFunctor_map_ofLocallyConstant_expTwoPiIMul (x : X) :
    Function.Exact
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of X) x).map
        (ofLocallyConstant I X).hom)
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of X) x).map
        (expTwoPiIMul I X).hom) :=
  (ShortComplex.ab_exact_iff_function_exact _).1 <|
    (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (X := TopCat.of X)
      (exponentialShortComplex I X)).1 (exponentialShortComplex_exact I X) x

/-- **Exactness on stalks at `𝒪ˣ`.** Every germ of a nowhere vanishing holomorphic function is
`exp(2πif)` for a germ `f` of a holomorphic function. -/
theorem stalkFunctor_map_expTwoPiIMul_surjective (x : X) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of X) x).map
      (expTwoPiIMul I X).hom) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1
    isLocallySurjective_expTwoPiIMul x

section CompactSpace

variable [I.Boundaryless]

variable {I X} in
/-- Every nowhere vanishing holomorphic function on a compact open set `U` is `exp(2πif)` for a
holomorphic function `f` on `U`: it is locally constant by the maximum principle, and so is `f`. -/
theorem expTwoPiIMul_app_surjective_of_compactSpace {U : Opens X} [IsManifold I 1 U]
    [CompactSpace U] :
    Function.Surjective ((expTwoPiIMul I X).hom.app (op U)) := by
  intro t
  let g := (unitsLift I X U).symm t.toMul
  have hg : IsLocallyConstant g := by
    refine .desc _ Units.val ?_ Units.val_injective
    exact ((Units.contMDiff_val.comp g.contMDiff).mdifferentiable (by simp)).isLocallyConstant
  let l := Function.surjInv surjective_expTwoPiIMulHom
  refine ⟨holomorphicStructureSheafModules.ofContMDiff (fun x ↦ l (.ofMul (g x)))
    (hg.comp (l ∘ Additive.ofMul)).contMDiff, expTwoPiIMul_app_eq_of_forall _ t.toMul fun x ↦ ?_⟩
  rw [holomorphicStructureSheafModules.ofContMDiff_apply]
  exact (congrArg Additive.toMul (Function.surjInv_eq surjective_expTwoPiIMulHom _)).trans
    (toMul_ofMul _)

/-- On a compact complex manifold the map `H¹(X, ℤ_X) → H¹(X, 𝒪)` of the exponential sequence is
injective. -/
theorem map_ofLocallyConstant_one_injective [IsManifold I 1 X] [CompactSpace X] :
    Function.Injective (Sheaf.H.map (ofLocallyConstant I X) 1) := by
  refine (exponentialShortComplex_shortExact I X).sheafHMap_f_injective 0 1 rfl fun y ↦ ?_
  have : CompactSpace (⊤ : Opens X) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨f, hf⟩ := expTwoPiIMul_app_surjective_of_compactSpace (I := I) (U := (⊤ : Opens X))
    (Sheaf.H.equiv₀ _ Limits.isTerminalTop y)
  exact ⟨(Sheaf.H.equiv₀ _ Limits.isTerminalTop).symm f,
    (Sheaf.H.equiv₀_symm_naturality _ _ f).trans <| (AddEquiv.symm_apply_eq _).2 hf⟩

end CompactSpace

end holomorphicAddCommGrpSheaf

end TauCeti
