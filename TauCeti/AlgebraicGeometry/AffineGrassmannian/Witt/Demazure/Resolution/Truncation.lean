/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure.Truncation
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
public import TauCeti.RingTheory.Grassmannian.Perfect
public import TauCeti.RingTheory.Grassmannian.RestrictScalars
public import TauCeti.RingTheory.Grassmannian.WittVector
import TauCeti.Algebra.Category.CommAlgCat.Perfect.Colimits
import TauCeti.RingTheory.WittVector.Quotient

/-!
# Truncating the Demazure resolution

Let `p` be a prime and `μ : Fin n → ℕ`. A point of the Demazure resolution `D_μ` over a reduced ring
`A` with `p = 0` is a chain `W(A)ⁿ = L 0 ⊇ L 1 ⊇ ⋯` of lattices. Its first `m` steps are a point of
`D_{min(μ, m)}`, whose type consists of the first `m` columns of `μ`. This defines a natural map
`D_μ → D_{min(μ, m)}`
(`TauCeti.AffineGrassmannian.wittDemazureResolutionTruncation`).

Suppose that all parts of `μ` are at most `m + 1`, so that one step is forgotten. On perfect
algebras over a commutative ring `k`, the fibre over a point `y` with values in `S` is a
Grassmannian: if `Λ` is the lattice of `y`, a finite projective `W(S)`-module, then the points of
the fibre over a perfect `S`-algebra `T` are the quotients of `T ⊗ Λ` which are finite projective
over `T` of rank `#{j | m < μ j}`, where `W(S)` acts on `T` through `W(S) → S → T`
(`TauCeti.AffineGrassmannian.isFiber_wittDemazureResolutionFiberMap`). The quotient attached to a
chain is `L m ⧸ L (m + 1)`. So the truncations present `D_μ` as an iterated fibration in perfected
Grassmannians.

## Main definitions

* `TauCeti.AffineGrassmannian.wittDemazureResolutionTruncation p n μ m`: the map
  `D_μ → D_{min(μ, m)}`.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittDemazureResolutionTruncation p n μ m k`: its
  restriction to perfect `k`-algebras.
* `TauCeti.AffineGrassmannian.wittDemazureResolutionFiber μ m y`: the Grassmannian functor of the
  lattice of `y`.
* `TauCeti.AffineGrassmannian.wittDemazureResolutionFiberMap hμ y`: its map to `D_μ`.
* `TauCeti.AffineGrassmannian.wittDemazureResolutionFiberIso`: the Grassmannian functor of the
  lattice `Λ` of `y` as that of an `S`-module `M ≅ Λ ⧸ p Λ`.
* `TauCeti.AffineGrassmannian.wittDemazureResolutionReductionFiberMap`: its map to `D_μ`.

## Main results

* `TauCeti.AffineGrassmannian.mem_step_wittDemazureResolutionFiberMap_iff`: the chain attached to a
  point of the Grassmannian.
* `TauCeti.AffineGrassmannian.isFiber_wittDemazureResolutionFiberMap`: the Grassmannian functor of
  the lattice of `y` is the fibre of the truncation over `y`.
* `TauCeti.AffineGrassmannian.isFiber_wittDemazureResolutionReductionFiberMap`: so is the
  Grassmannian functor of `M ≅ Λ ⧸ p Λ`, with chains described by
  `TauCeti.AffineGrassmannian.mem_step_wittDemazureResolutionReductionFiberMap_iff`.
* `TauCeti.AffineGrassmannian.map_wittDemazureResolutionReductionFiberMap_app`: the identification
  of the fibres with Grassmannians is compatible with base change along `S → S'`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory Finset Module TensorProduct CommAlgCat TauCeti.CommAlgCat
open scoped Module.Grassmannian

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe v u

variable {p n : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {m : ℕ}

local notation "𝕎" => WittVector p

variable (p n μ m) in
/-- **Truncation of the Demazure resolution.** The natural map `D_μ → D_{min(μ, m)}` which keeps the
first `m` steps of a chain of lattices. -/
noncomputable def wittDemazureResolutionTruncation :
    wittDemazureResolution.{u} p n μ ⟶ wittDemazureResolution p n fun j ↦ min (μ j) m where
  app _ := ↾(DemazureSublattice.truncate m WittVector.p_mem_nonZeroDivisors_of_isReduced)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    -- By definition both functors act on maps by base change (`wittDemazureResolution_map_apply`).
    exact DemazureSublattice.truncate_awayNatCastBaseChange (WittVector.map f.hom.hom)
      (awayNatCastBaseChange_standard _) _ _ x

variable (p n μ m) in
/-- The restriction of `TauCeti.AffineGrassmannian.wittDemazureResolutionTruncation` to perfect
`k`-algebras. -/
noncomputable def perfectAlgebraWittDemazureResolutionTruncation (k : Type v) [CommRing k] :
    perfectAlgebraWittDemazureResolution.{v, u} p n μ k ⟶
      perfectAlgebraWittDemazureResolution p n (fun j ↦ min (μ j) m) k :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (wittDemazureResolutionTruncation p n μ m))

/-- The truncation map sends a point to its truncation. -/
@[simp]
theorem wittDemazureResolutionTruncation_app_apply
    {A : (isReducedFpAlgebra.{u} p).FullSubcategory} (x : (wittDemazureResolution p n μ).obj A) :
    dsimp% (wittDemazureResolutionTruncation p n μ m).app A x =
      x.truncate m WittVector.p_mem_nonZeroDivisors_of_isReduced :=
  (rfl)

/-- On perfect `k`-algebras, the truncation map sends a point to its truncation. -/
theorem perfectAlgebraWittDemazureResolutionTruncation_app_apply {k : Type v} [CommRing k]
    {S : PerfectFpAlgCat.{u} p k} (x : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) μ
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))) :
    (perfectAlgebraWittDemazureResolutionTruncation p n μ m k).app S x =
      x.truncate m WittVector.p_mem_nonZeroDivisors_of_isReduced :=
  (rfl)

section Fiber

variable {k : Type u} [CommRing k] (hμ : ∀ j, μ j ≤ m + 1) {S : PerfectFpAlgCat.{u} p k}
  (y : DemazureSublattice (Ideal.span {(p : WittVector p S.obj)}) (fun j ↦ min (μ j) m)
    (standard (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj)) (Fin n)))

variable (μ m) in
/-- The Grassmannian functor of the lattice of `y`: a perfect `S`-algebra `T` goes to the quotients
of `T ⊗ Λ` which are finite projective of rank `#{j | m < μ j}` over `T`, where `Λ` is the lattice
of `y` and `W(S)` acts on `T` through `W(S) → S → T`. -/
noncomputable abbrev wittDemazureResolutionFiber : PerfectFpAlgCat.{u} p S.obj ⥤ Type u :=
  (CommAlgCat.isPerfectFpAlgebra.{u} (R := S.obj) p).ι ⋙
    CommAlgCat.restrictScalars WittVector.constantCoeff ⋙
      Grassmannian.functor (R := 𝕎 S.obj) (M := y.lattice.toSubmodule) #{j | m < μ j}

/-- The points of the fibre over `T` are the points of `D_μ(T)` whose truncation is the base change
of `y`. -/
private noncomputable def fiberEquiv (T : PerfectFpAlgCat.{u} p S.obj) :
    (wittDemazureResolutionFiber μ m y).obj T ≃
      {x : DemazureSublattice (Ideal.span {(p : 𝕎 T.obj)}) μ
          (standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n)) //
        x.truncate m WittVector.p_mem_nonZeroDivisors_of_isReduced =
          y.awayNatCastBaseChange (WittVector.map (algebraMap S.obj T.obj))
            (awayNatCastBaseChange_standard _)} :=
  (Grassmannian.wittReductionEquiv T _ (Ideal.map_span_natCast _ p)).symm.trans
    (DemazureSublattice.truncateFiberAwayNatCastEquiv (WittVector.map (algebraMap S.obj T.obj))
      (awayNatCastBaseChange_standard _) WittVector.p_mem_nonZeroDivisors_of_isReduced hμ y)

/-- `fiberEquiv` is `truncateFiberAwayNatCastEquiv` after the inverse of `wittReductionEquiv`. -/
private theorem fiberEquiv_apply (T : PerfectFpAlgCat.{u} p S.obj)
    (g : (wittDemazureResolutionFiber μ m y).obj T) :
    fiberEquiv hμ y T g =
      DemazureSublattice.truncateFiberAwayNatCastEquiv (WittVector.map (algebraMap S.obj T.obj))
        (awayNatCastBaseChange_standard _) WittVector.p_mem_nonZeroDivisors_of_isReduced hμ y
        ((Grassmannian.wittReductionEquiv T _ (Ideal.map_span_natCast _ p)).symm g) :=
  Equiv.trans_apply ..

/-- The structure map `S → T` of a perfect `S`-algebra acts on the points of the Demazure resolution
by base change along `W(S) → W(T)`. -/
private theorem map_perfectStructureMap_apply {μ : Fin n → ℕ} (T : PerfectFpAlgCat.{u} p S.obj)
    (y : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) μ
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))) :
    (perfectAlgebraWittDemazureResolution p n μ k).map (perfectStructureMap T) y =
      y.awayNatCastBaseChange (WittVector.map (algebraMap S.obj T.obj))
        (awayNatCastBaseChange_standard _) := by
  have h : (perfectStructureMap T).hom.hom.toRingHom = algebraMap S.obj T.obj :=
    RingHom.ext fun s ↦ perfectStructureMap_hom_hom_apply T s
  exact (perfectAlgebraWittDemazureResolution_map_apply _ y).trans
    (congrArg (fun f : S.obj →+* T.obj ↦ y.awayNatCastBaseChange (WittVector.map f)
      (awayNatCastBaseChange_standard _)) h)

/-- `fiberEquiv` is natural. -/
private theorem fiberEquiv_map {T T' : PerfectFpAlgCat.{u} p S.obj} (χ : T ⟶ T')
    (g : (wittDemazureResolutionFiber μ m y).obj T) :
    (fiberEquiv hμ y T' ((wittDemazureResolutionFiber μ m y).map χ g)).val =
      (fiberEquiv hμ y T g).val.awayNatCastBaseChange
        (WittVector.map (χ.hom.hom : T.obj →+* T'.obj)) (awayNatCastBaseChange_standard _) := by
  have hχ : ((wittVector p S.obj).map χ.hom).hom.toRingHom =
      WittVector.map (χ.hom.hom : T.obj →+* T'.obj) :=
    RingHom.ext fun w ↦ wittVector_map_hom_apply p χ.hom w
  refine Eq.trans ?_ (congrArg (fun f : 𝕎 T.obj →+* 𝕎 T'.obj ↦
    (fiberEquiv hμ y T g).val.awayNatCastBaseChange f (awayNatCastBaseChange_standard _)) hχ)
  rw [fiberEquiv_apply, fiberEquiv_apply]
  -- By definition `(wittVector p S.obj).obj T.obj` is the ring `W(T)`, on which `W(S)` acts through
  -- `WittVector.map`.
  exact DemazureSublattice.coe_truncateFiberAwayNatCastEquiv_of_comapMkQ_eq
    (WittVector.map (algebraMap S.obj T.obj)) (awayNatCastBaseChange_standard _)
    WittVector.p_mem_nonZeroDivisors_of_isReduced hμ y (WittVector.map (algebraMap S.obj T'.obj))
    (awayNatCastBaseChange_standard _) WittVector.p_mem_nonZeroDivisors_of_isReduced
    ((wittVector p S.obj).map χ.hom).hom (awayNatCastBaseChange_standard _) _ _ <|
      Submodule.ext fun _ ↦
        (Grassmannian.mem_comapMkQ_wittReductionEquiv_symm_iff (Ideal.map_span_natCast _ p)).trans
          <| .symm <| Grassmannian.mem_span_rTensor_wittVector_image_iff (fun _ ↦
            Grassmannian.mem_comapMkQ_wittReductionEquiv_symm_iff (Ideal.map_span_natCast _ p)) χ

/-- **The fibre of the truncation, mapped to `D_μ`.** Let all parts of `μ` be at most `m + 1` and
let `y` be a point of `D_{min(μ, m)}` over `S`, with lattice `Λ`. Over a perfect `S`-algebra `T`, a
quotient of `T ⊗ Λ` which is finite projective of rank `#{j | m < μ j}` goes to the base change to
`T` of the chain of `y`, extended by the kernel of the composite of `W(T) ⊗ Λ → T ⊗ Λ` with the map
to this quotient
(`TauCeti.AffineGrassmannian.mem_step_wittDemazureResolutionFiberMap_iff`). -/
noncomputable def wittDemazureResolutionFiberMap :
    wittDemazureResolutionFiber μ m y ⟶
      perfectRestrictScalars (algebraMap k S.obj) ⋙
        perfectAlgebraWittDemazureResolution p n μ k where
  app T := ↾fun g ↦ (fiberEquiv hμ y T g).val
  naturality T T' χ := by
    apply ConcreteCategory.hom_ext
    intro g
    exact fiberEquiv_map hμ y χ g

private theorem wittDemazureResolutionFiberMap_app_apply (T : PerfectFpAlgCat.{u} p S.obj)
    (g : (wittDemazureResolutionFiber μ m y).obj T) :
    (wittDemazureResolutionFiberMap hμ y).app T g = (fiberEquiv hμ y T g).val :=
  (rfl)

/-- After the index `m`, the chain attached to a point `g` of the Grassmannian of `T ⊗ Λ` consists
of the image in `W(T)[1/p]ⁿ` of the preimage of the kernel of `g` under `W(T) ⊗ Λ → T ⊗ Λ`. -/
theorem mem_step_wittDemazureResolutionFiberMap_iff {T : PerfectFpAlgCat.{u} p S.obj}
    {g : (wittDemazureResolutionFiber μ m y).obj T} {i : ℕ} (hi : m < i)
    {v : Fin n → Localization.Away (p : 𝕎 T.obj)} :
    v ∈ DemazureSublattice.step (I := Ideal.span {(p : 𝕎 T.obj)}) (μ := μ)
        (Λ₀ := standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n))
        ((wittDemazureResolutionFiberMap hμ y).app T g) i ↔
      ∃ z : (wittVector p S.obj).obj T.obj ⊗[𝕎 S.obj] y.lattice.toSubmodule,
        ((wittVectorConstantCoeff p S.obj).app T.obj).hom.toLinearMap.rTensor _ z ∈ g.toSubmodule ∧
          (y.lattice.awayNatCastBaseChangeEquiv (B' := 𝕎 T.obj)
            (WittVector.map (algebraMap S.obj T.obj)) z : Fin n → _) = v := by
  rw [wittDemazureResolutionFiberMap_app_apply, fiberEquiv_apply]
  -- By definition `(wittVector p S.obj).obj T.obj` is the ring `W(T)`, on which `W(S)` acts through
  -- `WittVector.map`.
  refine (iff_of_eq (congrArg (v ∈ ·) (DemazureSublattice.step_truncateFiberAwayNatCastEquiv_of_lt
    (WittVector.map (algebraMap S.obj T.obj)) (awayNatCastBaseChange_standard _)
    WittVector.p_mem_nonZeroDivisors_of_isReduced hμ y hi _))).trans <|
      Submodule.mem_map.trans <| exists_congr fun z ↦ and_congr
        (Grassmannian.mem_comapMkQ_wittReductionEquiv_symm_iff (Ideal.map_span_natCast _ p)) ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]

/-- **The fibres of the truncation are Grassmannians.** Let all parts of `μ` be at most `m + 1` and
let `y` be a point of `D_{min(μ, m)}` with values in a perfect `k`-algebra `S`. The fibre over `y`
of `D_μ → D_{min(μ, m)}` is the functor on perfect `S`-algebras `T` of the quotients of `T ⊗ Λ`
which are finite projective of rank `#{j | m < μ j}` over `T`, where `Λ` is the lattice of `y`. -/
theorem isFiber_wittDemazureResolutionFiberMap :
    FunctorOfPoints.Perfect.IsFiber (perfectAlgebraWittDemazureResolutionTruncation p n μ m k) y
      (wittDemazureResolutionFiberMap hμ y) where
  injective T := by
    simpa only [← wittDemazureResolutionFiberMap_app_apply, Function.comp_def] using
      Subtype.val_injective.comp (fiberEquiv hμ y T).injective
  mem_range_iff {T x} := by
    rw [map_perfectStructureMap_apply]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨g, rfl⟩
      rw [wittDemazureResolutionFiberMap_app_apply]
      exact (fiberEquiv hμ y T g).property
    · obtain ⟨g, hg⟩ := (fiberEquiv hμ y T).surjective ⟨x, hx⟩
      exact ⟨g, (wittDemazureResolutionFiberMap_app_apply hμ y T g).trans (congrArg Subtype.val hg)⟩

/-! ### The fibre in terms of the reduction of the lattice

The fibre over `y` depends only on the `S`-module `Λ ⧸ p Λ`. If a surjection `ψ : Λ → M` onto an
`S`-module, semilinear over `W(S) → S`, has kernel `p Λ`, then `M` can be used instead. -/

section Reduction

variable {M : Type u} [AddCommGroup M] [Module S.obj M]
  {ψ : y.lattice.toSubmodule →ₛₗ[(WittVector.constantCoeff : WittVector p S.obj →+* S.obj)] M}
  (hψ : Function.Surjective ψ)
  (hker : LinearMap.ker ψ ≤ Ideal.span {(p : WittVector p S.obj)} • ⊤)

/-- The Grassmannian functor of the lattice `Λ` of `y` is the Grassmannian functor of the `S`-module
`M ≅ Λ ⧸ p Λ`. -/
noncomputable def wittDemazureResolutionFiberIso :
    wittDemazureResolutionFiber μ m y ≅ Grassmannian.perfectFunctor p M #{j | m < μ j} :=
  Functor.isoWhiskerLeft _ (Grassmannian.restrictScalarsFunctorIso
    (WittVector.constantCoeff_surjective p) hψ (hker.trans_eq (congrArg (· • ⊤)
      (WittVector.ker_constantCoeff_of_natCast_eq_zero S.property.natCast_eq_zero).symm)) _)

/-- A point `g` of the Grassmannian of `T ⊗ M` corresponds to the preimage of its kernel under
`T ⊗ Λ → T ⊗ M`. -/
theorem mem_wittDemazureResolutionFiberIso_inv_iff {T : PerfectFpAlgCat.{u} p S.obj}
    {g : (Grassmannian.perfectFunctor p M #{j | m < μ j}).obj T}
    {z : (CommAlgCat.restrictScalars (WittVector.constantCoeff : 𝕎 S.obj →+* S.obj)).obj T.obj
      ⊗[𝕎 S.obj] y.lattice.toSubmodule} :
    z ∈ ((wittDemazureResolutionFiberIso y hψ hker).inv.app T g).toSubmodule ↔
      ψ.restrictScalarsTensorMap T.obj z ∈ g.toSubmodule := by
  rw [wittDemazureResolutionFiberIso, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app]
  exact Grassmannian.mem_restrictScalarsFunctorIso_inv_iff _ hψ _

/-- **The fibre of the truncation in terms of `M ≅ Λ ⧸ p Λ`, mapped to `D_μ`.** Over a perfect
`S`-algebra `T`, a quotient of `T ⊗ M` which is finite projective of rank `#{j | m < μ j}` goes to
the base change to `T` of the chain of `y`, extended by the kernel of the composite of
`W(T) ⊗ Λ → T ⊗ M` with the map to this quotient
(`TauCeti.AffineGrassmannian.mem_step_wittDemazureResolutionReductionFiberMap_iff`). -/
noncomputable def wittDemazureResolutionReductionFiberMap :
    Grassmannian.perfectFunctor p M #{j | m < μ j} ⟶
      perfectRestrictScalars (algebraMap k S.obj) ⋙
        perfectAlgebraWittDemazureResolution p n μ k :=
  (wittDemazureResolutionFiberIso y hψ hker).inv ≫ wittDemazureResolutionFiberMap hμ y

/-- After the index `m`, the chain attached to a point `g` of the Grassmannian of `T ⊗ M` consists
of the image in `W(T)[1/p]ⁿ` of the preimage of the kernel of `g` under `W(T) ⊗ Λ → T ⊗ M`. -/
theorem mem_step_wittDemazureResolutionReductionFiberMap_iff {T : PerfectFpAlgCat.{u} p S.obj}
    {g : (Grassmannian.perfectFunctor p M #{j | m < μ j}).obj T} {i : ℕ} (hi : m < i)
    {v : Fin n → Localization.Away (p : 𝕎 T.obj)} :
    v ∈ DemazureSublattice.step (I := Ideal.span {(p : 𝕎 T.obj)}) (μ := μ)
        (Λ₀ := standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n))
        ((wittDemazureResolutionReductionFiberMap hμ y hψ hker).app T g) i ↔
      ∃ z : (wittVector p S.obj).obj T.obj ⊗[𝕎 S.obj] y.lattice.toSubmodule,
        ψ.restrictScalarsTensorMap T.obj
          (((wittVectorConstantCoeff p S.obj).app T.obj).hom.toLinearMap.rTensor _ z) ∈
            g.toSubmodule ∧
          (y.lattice.awayNatCastBaseChangeEquiv (B' := 𝕎 T.obj)
            (WittVector.map (algebraMap S.obj T.obj)) z : Fin n → _) = v := by
  rw [wittDemazureResolutionReductionFiberMap, NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact (mem_step_wittDemazureResolutionFiberMap_iff hμ y hi).trans <| exists_congr fun z ↦
    and_congr_left fun _ ↦ mem_wittDemazureResolutionFiberIso_inv_iff y hψ hker

/-- **The fibres of the truncation through the reduction of the lattice.** The Grassmannian functor
of `M ≅ Λ ⧸ p Λ` is the fibre of the truncation over `y`. -/
theorem isFiber_wittDemazureResolutionReductionFiberMap :
    FunctorOfPoints.Perfect.IsFiber (perfectAlgebraWittDemazureResolutionTruncation p n μ m k) y
      (wittDemazureResolutionReductionFiberMap hμ y hψ hker) :=
  (isFiber_wittDemazureResolutionFiberMap hμ y).iso_comp
    (wittDemazureResolutionFiberIso y hψ hker).symm

/-! ### Compatibility with base change -/

/-- The map `W(T) ⊗ Λ → T ⊗ M` sends `w ⊗ v` to `w₀ ⊗ ψ v`, with `w₀` the constant coefficient. -/
private theorem restrictScalarsTensorMap_rTensor_tmul (T : PerfectFpAlgCat.{u} p S.obj)
    (w : (wittVector p S.obj).obj T.obj) (v : y.lattice.toSubmodule) :
    ψ.restrictScalarsTensorMap T.obj
        (((wittVectorConstantCoeff p S.obj).app T.obj).hom.toLinearMap.rTensor _
          (w ⊗ₜ[𝕎 S.obj] v)) =
      (WittVector.constantCoeff (R := T.obj) w) ⊗ₜ[S.obj] ψ v := by
  rw [LinearMap.rTensor_tmul, LinearMap.baseChangeₛₗ_tmul]
  exact congrArg (· ⊗ₜ[S.obj] ψ v) (wittVectorConstantCoeff_app_hom_apply p T.obj w)

/-- If a map `χ : S ⟶ S'` with underlying ring map `ρ` sends the point `y` of the Demazure
resolution to `y'`, then the lattice of `y'` is the base change of the lattice of `y` along `W(ρ)`.
-/
theorem lattice_awayNatCastBaseChange_eq_of_map_eq {μ : Fin n → ℕ} {S' : PerfectFpAlgCat.{u} p k}
    {χ : S ⟶ S'} {ρ : S.obj →+* S'.obj} (hρ : (χ.hom.hom : S.obj →+* S'.obj) = ρ)
    {y : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) μ
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))}
    {y' : DemazureSublattice (Ideal.span {(p : 𝕎 S'.obj)}) μ
      (standard (𝕎 S'.obj) (Localization.Away (p : 𝕎 S'.obj)) (Fin n))}
    (h : (perfectAlgebraWittDemazureResolution p n μ k).map χ y = y') :
    y.lattice.awayNatCastBaseChange (WittVector.map ρ) = y'.lattice := by
  subst hρ
  exact (y.lattice_awayNatCastBaseChange (WittVector.map (χ.hom.hom : S.obj →+* S'.obj))
    (awayNatCastBaseChange_standard _)).symm.trans (congrArg DemazureSublattice.lattice h)

variable {S' : PerfectFpAlgCat.{u} p k} {χ : S ⟶ S'} {ρ : S.obj →+* S'.obj}
  (hρ : (χ.hom.hom : S.obj →+* S'.obj) = ρ) {y}
  {y' : DemazureSublattice (Ideal.span {(p : WittVector p S'.obj)}) (fun j ↦ min (μ j) m)
    (standard (WittVector p S'.obj) (Localization.Away (p : WittVector p S'.obj)) (Fin n))}
  {M' : Type u} [AddCommGroup M'] [Module S'.obj M']
  {ψ' : y'.lattice.toSubmodule →ₛₗ[(WittVector.constantCoeff : WittVector p S'.obj →+* S'.obj)] M'}
  (hψ' : Function.Surjective ψ')
  (hker' : LinearMap.ker ψ' ≤ Ideal.span {(p : WittVector p S'.obj)} • ⊤)

/-- Under `W(T) ⊗ Λ ≃ W(T) ⊗ Λ'`, the maps `W(T) ⊗ Λ → T ⊗ M → T ⊗ M'` and
`W(T) ⊗ Λ' → T ⊗ M'` correspond to each other. -/
private theorem restrictScalarsTensorMap_awayNatCastBaseChangeTrans
    (hΛ : y.lattice.awayNatCastBaseChange (WittVector.map ρ) = y'.lattice) (l : M →ₛₗ[ρ] M')
    (hl : ∀ v, l (ψ v) = ψ' (awayNatCastBaseChangeMap _ hΛ v)) (T : PerfectFpAlgCat.{u} p S'.obj)
    (z : (wittVector p S.obj).obj ((perfectRestrictScalars ρ).obj T).obj
      ⊗[𝕎 S.obj] y.lattice.toSubmodule) :
    ψ'.restrictScalarsTensorMap T.obj
        (((wittVectorConstantCoeff p S'.obj).app T.obj).hom.toLinearMap.rTensor _
          (awayNatCastBaseChangeTrans (B'' := 𝕎 T.obj) _ (WittVector.map (algebraMap S'.obj T.obj))
            (WittVector.map_comp (p := p) ρ (algebraMap S'.obj T.obj)) hΛ z)) =
      l.restrictScalarsTensorMap T.obj
        (ψ.restrictScalarsTensorMap ((perfectRestrictScalars ρ).obj T).obj
          (((wittVectorConstantCoeff p S.obj).app
            ((perfectRestrictScalars ρ).obj T).obj).hom.toLinearMap.rTensor _ z)) := by
  let T₀ := (perfectRestrictScalars ρ).obj T
  let L := awayNatCastBaseChangeTrans _ (WittVector.map (algebraMap S'.obj T.obj))
    (WittVector.map_comp (p := p) ρ (algebraMap S'.obj T.obj)) hΛ
  let F := (ψ'.restrictScalarsTensorMap T.obj).toAddMonoidHom.comp
    (((wittVectorConstantCoeff p S'.obj).app T.obj).hom.toLinearMap.rTensor _).toAddMonoidHom
  let F₀ := (l.restrictScalarsTensorMap T.obj).toAddMonoidHom.comp <|
    (ψ.restrictScalarsTensorMap T₀.obj).toAddMonoidHom.comp
      (((wittVectorConstantCoeff p S.obj).app T₀.obj).hom.toLinearMap.rTensor _).toAddMonoidHom
  -- By definition the two sides are `F (L z)` and `F₀ z`.
  change F (L z) = F₀ z
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    exact (congrArg F (map_add L z z')).trans <| (map_add F _ _).trans <|
      congr($hz + $hz').trans (map_add F₀ z z').symm
  | tmul w v =>
    -- Both sides are `w₀ ⊗ l (ψ v)`, with `w₀` the constant coefficient of `w`.
    refine (congrArg F (awayNatCastBaseChangeTrans_tmul (B'' := 𝕎 T.obj) _ _ _ hΛ w v)).trans ?_
    have h₁ := restrictScalarsTensorMap_rTensor_tmul y' (ψ := ψ') T w
      (awayNatCastBaseChangeMap _ hΛ v)
    have h₀ := restrictScalarsTensorMap_rTensor_tmul y (ψ := ψ) T₀ w v
    refine h₁.trans (Eq.trans ?_ (congrArg (l.restrictScalarsTensorMap T.obj) h₀).symm)
    rw [← hl]
    -- By definition `restrictScalarsTensorMap` is a case of `LinearMap.baseChangeₛₗ`.
    exact (LinearMap.baseChangeₛₗ_tmul (A := T₀.obj) (B := T.obj) (τ := .id T.obj) l _ _ _).symm

/-- The identity of `T`, as a map between the two `k`-algebra structures through `S` and through
`S'`, acts as the identity on the points of `D_μ`. -/
private theorem perfectAlgebraWittDemazureResolution_map_eq_self (T : PerfectFpAlgCat.{u} p S'.obj)
    (φ : (perfectRestrictScalars (algebraMap k S.obj)).obj ((perfectRestrictScalars ρ).obj T) ⟶
      (perfectRestrictScalars (algebraMap k S'.obj)).obj T)
    (hφ : ∀ t : T.obj, φ.hom.hom t = t)
    (x : DemazureSublattice (Ideal.span {(p : 𝕎 T.obj)}) μ
      (standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n))) :
    (perfectAlgebraWittDemazureResolution p n μ k).map φ x = x := by
  have hφ' : (φ.hom.hom.toRingHom : T.obj →+* T.obj) = RingHom.id _ := RingHom.ext hφ
  refine (perfectAlgebraWittDemazureResolution_map_apply φ x).trans <| Eq.trans ?_
    x.awayNatCastBaseChange_id
  exact congr(DemazureSublattice.awayNatCastBaseChange
    $((congrArg (WittVector.map (p := p)) hφ').trans (WittVector.map_id T.obj)) _ x)

/-- **The fibres of the truncation are compatible with base change.** Let `χ : S ⟶ S'`, with
underlying ring map `ρ`, send `y` to `y'`, let `M` and `M'` be the reductions of their lattices `Λ`
and `Λ'`, and let `l : M → M'` be the semilinear map induced by `Λ → Λ'`. For a perfect `S'`-algebra
`T`, if the kernel of a quotient `g₀` of `T ⊗ M` is the preimage of the kernel of a quotient `g` of
`T ⊗ M'`, then `g₀` and `g` define the same point of `D_μ`. The identity `φ` of `T` is written out
because the `k`-algebra structures of `T` through `S` and through `S'` agree only propositionally.
-/
theorem map_wittDemazureResolutionReductionFiberMap_app
    (h : (perfectAlgebraWittDemazureResolution p n _ k).map χ y = y') (l : M →ₛₗ[ρ] M')
    (hl : ∀ v, l (ψ v) =
      ψ' (awayNatCastBaseChangeMap _ (lattice_awayNatCastBaseChange_eq_of_map_eq hρ h) v))
    (T : PerfectFpAlgCat.{u} p S'.obj)
    (φ : (perfectRestrictScalars (algebraMap k S.obj)).obj ((perfectRestrictScalars ρ).obj T) ⟶
      (perfectRestrictScalars (algebraMap k S'.obj)).obj T)
    (hφ : ∀ t : T.obj, φ.hom.hom t = t)
    {g : (Grassmannian.perfectFunctor p M' #{j | m < μ j}).obj T}
    {g₀ : (Grassmannian.perfectFunctor p M #{j | m < μ j}).obj ((perfectRestrictScalars ρ).obj T)}
    (hg : ∀ z, z ∈ g₀.toSubmodule ↔ l.restrictScalarsTensorMap T.obj z ∈ g.toSubmodule) :
    (perfectAlgebraWittDemazureResolution p n μ k).map φ
        ((wittDemazureResolutionReductionFiberMap hμ y hψ hker).app _ g₀) =
      (wittDemazureResolutionReductionFiberMap hμ y' hψ' hker').app T g := by
  subst hρ
  let D := DemazureSublattice (Ideal.span {(p : 𝕎 T.obj)}) μ
    (standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n))
  let T₀ := (perfectRestrictScalars (χ.hom.hom : S.obj →+* S'.obj)).obj T
  let x₀ : D := (wittDemazureResolutionReductionFiberMap hμ y hψ hker).app T₀ g₀
  let x : D := (wittDemazureResolutionReductionFiberMap hμ y' hψ' hker').app T g
  have hx₀ := perfectAlgebraWittDemazureResolution_map_eq_self T φ hφ x₀
  -- The two points have the same truncation.
  have htr : x₀.truncate m WittVector.p_mem_nonZeroDivisors_of_isReduced =
      x.truncate m WittVector.p_mem_nonZeroDivisors_of_isReduced := by
    have h₁ := (isFiber_wittDemazureResolutionReductionFiberMap hμ y hψ hker).app_map_app
      (T := T₀) g₀ φ
    have h₂ := (isFiber_wittDemazureResolutionReductionFiberMap hμ y' hψ' hker').app_app (T := T) g
    have hs : perfectStructureMap T₀ ≫ φ = χ ≫ perfectStructureMap T := by
      refine ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun s ↦ ?_))
      exact (hφ _).trans <| (perfectStructureMap_hom_hom_apply T₀ s).trans
        (perfectStructureMap_hom_hom_apply T (χ.hom.hom s)).symm
    have h₃ := h₁.trans <|
      (congr((perfectAlgebraWittDemazureResolution p n _ k).map $hs y)).trans <|
      (Functor.map_comp_apply _ _ _ _).trans <| (congrArg _ h).trans h₂.symm
    have ht (x : D) := perfectAlgebraWittDemazureResolutionTruncation_app_apply (μ := μ) (m := m)
      (S := (perfectRestrictScalars (algebraMap k S'.obj)).obj T) x
    exact (ht x₀).symm.trans <| (congrArg _ hx₀.symm).trans <| h₃.trans (ht x)
  refine hx₀.trans (DemazureSublattice.ext fun i ↦ ?_)
  rcases le_or_gt i m with hi | hi
  · have := congrArg (DemazureSublattice.step · i) htr
    simpa only [DemazureSublattice.step_truncate, min_eq_left hi] using this
  -- The steps after `m` correspond under `W(T) ⊗ Λ ≃ W(T) ⊗ Λ'`.
  have hl' := lattice_awayNatCastBaseChange_eq_of_map_eq rfl h
  let L := awayNatCastBaseChangeTrans _ (WittVector.map (algebraMap S'.obj T.obj))
    (WittVector.map_comp (p := p) (χ.hom.hom : S.obj →+* S'.obj) (algebraMap S'.obj T.obj)) hl'
  ext v
  refine (mem_step_wittDemazureResolutionReductionFiberMap_iff hμ y hψ hker (T := T₀) hi).trans
    (Iff.trans ?_
      (mem_step_wittDemazureResolutionReductionFiberMap_iff hμ y' hψ' hker' (T := T) hi).symm)
  refine L.toEquiv.exists_congr fun z ↦ and_congr ((hg _).trans (iff_of_eq
    (congrArg (· ∈ g.toSubmodule)
      (restrictScalarsTensorMap_awayNatCastBaseChangeTrans hl' l hl T z).symm)))
    (iff_of_eq (congrArg (· = v) ?_))
  exact (awayNatCastBaseChangeEquiv_awayNatCastBaseChangeTrans _ _ _ hl' z).symm

end Reduction

end Fiber

end TauCeti.AffineGrassmannian
