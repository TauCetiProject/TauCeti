/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure.Truncation
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
public import TauCeti.RingTheory.Grassmannian.RestrictScalars
public import TauCeti.RingTheory.Grassmannian.WittVector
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
* `TauCeti.AffineGrassmannian.perfectGrassmannian S r M`: the Grassmannian functor of an `S`-module.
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

variable {r : ℕ} (hr : #{j | m < μ j} = r) {M : Type u} [AddCommGroup M] [Module S.obj M]
  {ψ : y.lattice.toSubmodule →ₛₗ[(WittVector.constantCoeff : WittVector p S.obj →+* S.obj)] M}
  (hψ : Function.Surjective ψ)
  (hker : LinearMap.ker ψ = Ideal.span {(p : WittVector p S.obj)} • ⊤)

variable (S r M) in
/-- The Grassmannian functor of an `S`-module `M`: a perfect `S`-algebra `T` goes to the quotients
of `T ⊗ M` which are finite projective of rank `r` over `T`. -/
noncomputable abbrev perfectGrassmannian : PerfectFpAlgCat.{u} p S.obj ⥤ Type u :=
  (CommAlgCat.isPerfectFpAlgebra.{u} (R := S.obj) p).ι ⋙
    Grassmannian.functor (R := S.obj) (M := M) r

/-- The Grassmannian functor of the lattice `Λ` of `y` is the Grassmannian functor of the `S`-module
`M ≅ Λ ⧸ p Λ`. -/
noncomputable def wittDemazureResolutionFiberIso :
    wittDemazureResolutionFiber μ m y ≅ perfectGrassmannian S r M :=
  hr ▸ Functor.isoWhiskerLeft _ (Grassmannian.restrictScalarsFunctorIso
    (WittVector.constantCoeff_surjective p) hψ (hker.trans (congrArg (· • ⊤)
      (WittVector.ker_constantCoeff_of_natCast_eq_zero S.property.natCast_eq_zero).symm)) _)

/-- A point `g` of the Grassmannian of `T ⊗ M` corresponds to the preimage of its kernel under
`T ⊗ Λ → T ⊗ M`. -/
theorem mem_wittDemazureResolutionFiberIso_inv_iff {T : PerfectFpAlgCat.{u} p S.obj}
    {g : (perfectGrassmannian S r M).obj T}
    {z : (CommAlgCat.restrictScalars (WittVector.constantCoeff : 𝕎 S.obj →+* S.obj)).obj T.obj
      ⊗[𝕎 S.obj] y.lattice.toSubmodule} :
    z ∈ ((wittDemazureResolutionFiberIso y hr hψ hker).inv.app T g).toSubmodule ↔
      Grassmannian.restrictScalarsTensorMap ψ T.obj z ∈ g.toSubmodule := by
  subst hr
  have h : (wittDemazureResolutionFiberIso y rfl hψ hker).hom.app T
      ((wittDemazureResolutionFiberIso y rfl hψ hker).inv.app T g) = g := by simp
  conv_rhs => rw [← h]
  exact Grassmannian.restrictScalarsTensorMap_mem_iff.symm

/-- **The fibre of the truncation in terms of `M ≅ Λ ⧸ p Λ`, mapped to `D_μ`.** Over a perfect
`S`-algebra `T`, a quotient of `T ⊗ M` which is finite projective of rank `r = #{j | m < μ j}` goes
to the base change to `T` of the chain of `y`, extended by the kernel of the composite of
`W(T) ⊗ Λ → T ⊗ M` with the map to this quotient
(`TauCeti.AffineGrassmannian.mem_step_wittDemazureResolutionReductionFiberMap_iff`). -/
noncomputable def wittDemazureResolutionReductionFiberMap :
    perfectGrassmannian S r M ⟶
      perfectRestrictScalars (algebraMap k S.obj) ⋙
        perfectAlgebraWittDemazureResolution p n μ k :=
  (wittDemazureResolutionFiberIso y hr hψ hker).inv ≫ wittDemazureResolutionFiberMap hμ y

/-- After the index `m`, the chain attached to a point `g` of the Grassmannian of `T ⊗ M` consists
of the image in `W(T)[1/p]ⁿ` of the preimage of the kernel of `g` under `W(T) ⊗ Λ → T ⊗ M`. -/
theorem mem_step_wittDemazureResolutionReductionFiberMap_iff {T : PerfectFpAlgCat.{u} p S.obj}
    {g : (perfectGrassmannian S r M).obj T} {i : ℕ} (hi : m < i)
    {v : Fin n → Localization.Away (p : 𝕎 T.obj)} :
    v ∈ DemazureSublattice.step (I := Ideal.span {(p : 𝕎 T.obj)}) (μ := μ)
        (Λ₀ := standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n))
        ((wittDemazureResolutionReductionFiberMap hμ y hr hψ hker).app T g) i ↔
      ∃ z : (wittVector p S.obj).obj T.obj ⊗[𝕎 S.obj] y.lattice.toSubmodule,
        Grassmannian.restrictScalarsTensorMap ψ T.obj
          (((wittVectorConstantCoeff p S.obj).app T.obj).hom.toLinearMap.rTensor _ z) ∈
            g.toSubmodule ∧
          (y.lattice.awayNatCastBaseChangeEquiv (B' := 𝕎 T.obj)
            (WittVector.map (algebraMap S.obj T.obj)) z : Fin n → _) = v := by
  rw [wittDemazureResolutionReductionFiberMap, NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact (mem_step_wittDemazureResolutionFiberMap_iff hμ y hi).trans <| exists_congr fun z ↦
    and_congr_left fun _ ↦ mem_wittDemazureResolutionFiberIso_inv_iff y hr hψ hker

/-- **The fibres of the truncation through the reduction of the lattice.** The Grassmannian functor
of `M ≅ Λ ⧸ p Λ` is the fibre of the truncation over `y`. -/
theorem isFiber_wittDemazureResolutionReductionFiberMap :
    FunctorOfPoints.Perfect.IsFiber (perfectAlgebraWittDemazureResolutionTruncation p n μ m k) y
      (wittDemazureResolutionReductionFiberMap hμ y hr hψ hker) :=
  (isFiber_wittDemazureResolutionFiberMap hμ y).iso_comp
    (wittDemazureResolutionFiberIso y hr hψ hker).symm

end Reduction

end Fiber

end TauCeti.AffineGrassmannian
