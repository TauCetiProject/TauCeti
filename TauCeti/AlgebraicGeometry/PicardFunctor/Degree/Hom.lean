/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.LocallyConstant
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.ShortExact
import Mathlib.CategoryTheory.Sites.Abelian
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# The degree homomorphism of the relative Picard sheaf

For a smooth proper family of curves over a locally Noetherian base, the degree of a
Picard section is the unique locally constant function agreeing with fibre degree on all
local line-bundle representatives. This works on arbitrary test schemes. In particular
a disconnected test scheme can carry a section of several different fibre degrees.

For geometrically connected fibres, degree gives a short exact sequence of fppf sheaves
`0 → Pic⁰ → Pic → ℤ → 0`. Surjectivity is local on the test scheme. A degree-one class
exists over the curve by the diagonal construction, even in the absence of a section
over the base.

* `existsUnique_relativePicardFppfSheaf_degree` characterizes the locally constant function
  using `relativePicardFppfSheafDegree` and its local constancy.
* `relativePicardFppfSheafDegreeHom` is the homomorphism on sections.
* `relativePicardFppfSheafDegree_shortExact` identifies its sheaf kernel and cokernel
  using `range_relativePicardDegreeZeroFppfSheafι` and the classes over the curve from
  `relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty`.

## References

* S. L. Kleiman, *The Picard scheme*, proof of Theorem 4.8 and Exercise 5.23.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A function is the degree of a Picard section exactly when it agrees with fibre degree
on every line bundle representing a restriction of the section. The field of a test
point need not be algebraically closed. -/
theorem relativePicardFppfSheafDegree_eq_iff [QuasiCompact f] [QuasiSeparated f]
    {T : Over S} (σ : (relativePicardFppfSheaf f).obj.obj (op T)) (d : T.left → ℤ) :
    relativePicardFppfSheafDegree f σ = d ↔
      ∀ (U : Over S) (g : U ⟶ T) (a : LineBundleClass (pullback U.hom f)),
        (relativePicardToFppfSheaf f).app (op U) (relativePicardAddPresheafMk f (op U) a) =
          (relativePicardFppfSheaf f).obj.map g.op σ →
        ∀ (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ U.left) (p : Spec (.of K)),
          relativePicardFiberDegree f (T := op U) ξ (QuotientGroup.mk a) = d (g.left (ξ p)) := by
  constructor
  · rintro rfl U g a ha K _ ξ p
    rw [Subsingleton.elim p default, ← relativePicardFppfSheafDegree_toFppfSheaf f ξ a,
      ha, relativePicardFppfSheafDegree_map, Quiver.Hom.unop_op]
  · intro h
    funext t
    -- A geometric point above t already admits an actual representative.
    let ξ := T.left.fromSpecAlgebraicClosure t
    let g : Over.mk (ξ ≫ T.hom) ⟶ T := Over.homMk ξ
    obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f (ξ ≫ T.hom)
      ((relativePicardFppfSheaf f).obj.map g.op σ)
    rw [← T.left.fromSpecAlgebraicClosure_apply t default,
      relativePicardFppfSheafDegree_apply_geometricPoint f ξ,
      relativePicardFppfSheafFiberDegree_eq_of_restrict_eq f ξ σ a ha]
    exact h _ g a ha _ (𝟙 _) default

variable [IsLocallyNoetherian S] [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- A section of the relative Picard sheaf on any test scheme has a unique locally constant
degree, computed from actual line bundles after restriction. -/
theorem existsUnique_relativePicardFppfSheaf_degree (T : Over S)
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) :
    ∃! d : LocallyConstant T.left ℤ, ∀ (U : Over S) (g : U ⟶ T)
      (a : LineBundleClass (pullback U.hom f)),
      (relativePicardToFppfSheaf f).app (op U) (relativePicardAddPresheafMk f (op U) a) =
        (relativePicardFppfSheaf f).obj.map g.op σ →
      ∀ (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ U.left) (p : Spec (.of K)),
        relativePicardFiberDegree f (T := op U) ξ (QuotientGroup.mk a) = d (g.left (ξ p)) := by
  simp_rw [← relativePicardFppfSheafDegree_eq_iff]
  exact ⟨⟨_, isLocallyConstant_relativePicardFppfSheafDegree f σ⟩, rfl,
    fun _ h ↦ DFunLike.coe_injective h.symm⟩

/-- Over a locally Noetherian base, the fibre degrees of a relative Picard presheaf class
are locally constant even when the test scheme is not locally Noetherian. -/
theorem exists_locallyConstant_relativePicardFiberDegree (T : Over S)
    (c : (relativePicardPresheaf f).obj (op T)) :
    ∃ d : LocallyConstant T.left ℤ, ∀ (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ T.left)
      (p : Spec (.of K)), relativePicardFiberDegree f (T := op T) ξ c = d (ξ p) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨d, hd, -⟩ := existsUnique_relativePicardFppfSheaf_degree f T
    ((relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) a))
  exact ⟨d, fun K _ ξ p ↦ by simpa using hd T (𝟙 T) a (by simp) K ξ p⟩

variable [GeometricallyConnected f]

/-- The degree homomorphism on sections, with values in locally constant integers. -/
def relativePicardFppfSheafDegreeHom (T : Over S) :
    (relativePicardFppfSheaf f).obj.obj (op T) →+ LocallyConstant T.left ℤ where
  toFun σ := ⟨_, isLocallyConstant_relativePicardFppfSheafDegree f σ⟩
  map_zero' := LocallyConstant.ext (relativePicardFppfSheafDegree_zero f)
  map_add' σ τ := LocallyConstant.ext (relativePicardFppfSheafDegree_add f σ τ)

/-- Evaluation of the degree homomorphism is the pointwise degree. -/
@[simp]
theorem relativePicardFppfSheafDegreeHom_apply (T : Over S)
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) (t : T.left) :
    relativePicardFppfSheafDegreeHom f T σ t = relativePicardFppfSheafDegree f σ t :=
  (rfl)

/-- Restricting a Picard section pulls back its locally constant degree. -/
@[simp]
theorem relativePicardFppfSheafDegreeHom_map {T U : Over S} (g : U ⟶ T)
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) :
    relativePicardFppfSheafDegreeHom f U ((relativePicardFppfSheaf f).obj.map g.op σ) =
      LocallyConstant.comap g.left.base.hom (relativePicardFppfSheafDegreeHom f T σ) := by
  ext t
  simp

/-- The fibre over the constant function with value `d` is the degree-`d` component. -/
theorem relativePicardFppfSheafDegreeHom_eq_const_iff {T : Over S}
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) (d : ℤ) :
    relativePicardFppfSheafDegreeHom f T σ = LocallyConstant.const _ d ↔
      σ ∈ (relativePicardDegreeFppfSubfunctor f d).obj (op T) := by
  rw [DFunLike.ext_iff, mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq]
  simp only [relativePicardFppfSheafDegreeHom_apply, LocallyConstant.coe_const,
    Function.const_apply]

/-- Exactness on sections at the Picard group. No global line-bundle representative for
the section is required. -/
theorem relativePicardFppfSheafDegreeHom_eq_zero_iff {T : Over S}
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) :
    relativePicardFppfSheafDegreeHom f T σ = 0 ↔
      ∃ τ, (relativePicardDegreeZeroFppfSheafι f).hom.app (op T) τ = σ := by
  -- The constant zero function is zero, and the subfunctor range is the sectionwise image.
  have h := relativePicardFppfSheafDegreeHom_eq_const_iff f σ 0
  rw [← range_relativePicardDegreeZeroFppfSheafι] at h
  exact h

/-- The morphism of fppf sheaves given by degree. The target uses Mathlib's continuous
maps to the discrete integers, lifted to the universe of the Picard sheaf. -/
def relativePicardFppfSheafDegreeMap :
    relativePicardFppfSheaf f ⟶ Sheaf.over (J := Scheme.fppfTopology)
      ⟨continuousMapPresheafAb (ULift.{u + 1} ℤ), Presheaf.IsSheaf.of_le
        Scheme.fppfTopology_le_fpqcTopology
        (isSheaf_fpqcTopology_continuousMapPresheafAb _)⟩ S where
  hom :=
    { app T := AddCommGrpCat.ofHom
        { toFun := fun σ ↦
            ((relativePicardFppfSheafDegreeHom f T.unop σ).map ULift.up).toContinuousMap
          map_zero' := by
            ext t
            simp
          map_add' σ τ := by
            ext t
            simp }
      naturality T U g := by
        ext σ
        apply ContinuousMap.ext
        intro t
        exact congrArg ULift.up (relativePicardFppfSheafDegree_map f g σ t) }

/-- The sheaf morphism on a test scheme is the degree homomorphism with lifted values. -/
@[simp]
theorem relativePicardFppfSheafDegreeMap_hom_app_apply {T : (Over S)ᵒᵖ}
    (σ : (relativePicardFppfSheaf f).obj.obj T) (t : T.unop.left) :
    DFunLike.coe (F := C(T.unop.left, ULift.{u + 1} ℤ))
        ((relativePicardFppfSheafDegreeMap f).hom.app T σ) t =
      ULift.up (relativePicardFppfSheafDegreeHom f T.unop σ t) :=
  (rfl)

/-- The degree of a section vanishes precisely when it comes from the degree-zero sheaf. -/
theorem relativePicardFppfSheafDegreeMap_hom_app_eq_zero_iff {T : (Over S)ᵒᵖ}
    (σ : (relativePicardFppfSheaf f).obj.obj T) :
    (relativePicardFppfSheafDegreeMap f).hom.app T σ = 0 ↔
      ∃ τ, (relativePicardDegreeZeroFppfSheafι f).hom.app T τ = σ := by
  rw [← relativePicardFppfSheafDegreeHom_eq_zero_iff f (T := T.unop)]
  refine (DFunLike.ext_iff (F := C(T.unop.left, ULift.{u + 1} ℤ))).trans ?_
  rw [DFunLike.ext_iff]
  refine forall_congr' fun t ↦ ?_
  rw [relativePicardFppfSheafDegreeMap_hom_app_apply]
  exact ⟨congrArg ULift.down, fun h ↦ ULift.ext h⟩

/-- The inclusion of the degree-zero sheaf is killed by the degree morphism. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroFppfSheafι_comp_relativePicardFppfSheafDegreeMap :
    relativePicardDegreeZeroFppfSheafι f ≫ relativePicardFppfSheafDegreeMap f = 0 := by
  ext T σ
  exact (relativePicardFppfSheafDegreeMap_hom_app_eq_zero_iff f _).2 ⟨σ, rfl⟩

/-- Degree is locally surjective for the fppf topology, including on disconnected tests. -/
instance : Sheaf.IsLocallySurjective (relativePicardFppfSheafDegreeMap f) where
  imageSieve_mem {T} d := by
    have := SmoothOfRelativeDimension.smooth 1 f
    let p := pullback.fst T.hom f
    let q := pullback.snd T.hom f
    -- On the curve over T, separate the clopen loci where the desired degree is constant.
    let D : C(T.left, ULift.{u + 1} ℤ) := d
    let e : LocallyConstant ↥(pullback T.hom f) ℤ :=
      ⟨fun x ↦ (D (p x)).down, (IsLocallyConstant.iff_continuous _).2
        (continuous_uliftDown.comp (D.continuous.comp p.continuous))⟩
    let V (n : ℤ) : (pullback T.hom f).Opens := (e.fiberClopens n).toOpens
    let j (n : ℤ) := (V n).ι ≫ p
    have hj : Presieve.ofArrows (fun n ↦ (V n : Scheme)) j ∈ Scheme.fppfPrecoverage T.left := by
      rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun t ↦ ?_, fun n ↦ ⟨inferInstance, inferInstance⟩⟩
      obtain ⟨x, rfl⟩ := p.surjective t
      exact ⟨e x, ⟨x, LocallyConstant.mem_fiberClopens.mpr rfl⟩, rfl⟩
    rw [GrothendieckTopology.mem_over_iff]
    refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hj)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨n⟩
    rw [Sieve.overEquiv_iff]
    let g : Over.mk (j n ≫ T.hom) ⟶ Over.mk f :=
      Over.homMk ((V n).ι ≫ q) (by
        simp only [Over.mk_hom, j, p, q, Category.assoc, pullback.condition])
    obtain ⟨σ, hσ⟩ := relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty f n
    refine ⟨(relativePicardFppfSheaf f).obj.map g.op σ, ?_⟩
    apply ContinuousMap.ext
    intro x
    rw [relativePicardFppfSheafDegreeMap_hom_app_apply, relativePicardFppfSheafDegreeHom_map,
      (relativePicardFppfSheafDegreeHom_eq_const_iff f σ n).2 hσ]
    exact ULift.ext (LocallyConstant.mem_fiberClopens.mp x.property).symm

/-- The degree sequence `0 → Pic⁰ → Pic → ℤ → 0` is short exact on the big fppf site.
The last term consists of locally constant functions on each test scheme. -/
theorem relativePicardFppfSheafDegree_shortExact :
    ShortComplex.ShortExact
      (ShortComplex.mk (relativePicardDegreeZeroFppfSheafι f) (relativePicardFppfSheafDegreeMap f)
        (relativePicardDegreeZeroFppfSheafι_comp_relativePicardFppfSheafDegreeMap f)) where
  exact := ShortComplex.exact_of_g_is_cokernel _ <|
    ShortComplex.gIsCokernelOfIsLocallySurjective fun _ σ hσ ↦
      (relativePicardFppfSheafDegreeMap_hom_app_eq_zero_iff f σ).1 hσ

end TauCeti.AlgebraicGeometry
