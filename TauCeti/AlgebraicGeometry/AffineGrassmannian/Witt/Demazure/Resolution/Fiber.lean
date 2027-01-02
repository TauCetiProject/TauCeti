/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure.Fiber
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration

/-!
# The fibres of the Demazure resolution are Demazure functors

Let `p` be a prime, `μ : Fin n → ℕ`, and let `Λ ⊆ W(S)ⁿ` be a lattice over a perfect `k`-algebra
`S`. The fibre over `Λ` of the map from `D_μ` to the functor of all lattices is the functor on
perfect `S`-algebras `T` of the chains of Demazure type `μ` between `W(T)ⁿ` and the lattice spanned
by `Λ`. Since the quotient of these two lattices is `W(T) ⊗ (W(S)ⁿ ⧸ Λ)`, the fibre is the Demazure
functor `Dem_μ(W(S)ⁿ ⧸ Λ)`
(`TauCeti.AffineGrassmannian.isFiber_wittDemazureResolutionLatticeFiberMap`). It depends only on the
`W(S)`-module `W(S)ⁿ ⧸ Λ`. If `Λ` lies in `Gr_{≤μ}(S)`, this is also the fibre over `Λ` of the
Demazure resolution `D_μ → Gr_{≤μ}`
(`TauCeti.AffineGrassmannian.isFiber_perfectAlgebraWittDemazureResolutionToSchubert`).

## Main definitions

* `TauCeti.AffineGrassmannian.wittDemazureResolutionLatticeFiberMap hΛ`: the map from the Demazure
  functor of `W(S)ⁿ ⧸ Λ` to `D_μ`.

## Main results

* `TauCeti.AffineGrassmannian.wittDemazureResolutionLatticeFiberMap_app_apply`: on points, this map
  is `TauCeti.ProjectiveLattice.DemazureSublattice.fiberAwayNatCastEquiv`.
* `TauCeti.AffineGrassmannian.mem_step_wittDemazureResolutionLatticeFiberMap_iff`: the chain of
  lattices attached to a Demazure filtration.
* `TauCeti.AffineGrassmannian.isFiber_wittDemazureResolutionLatticeFiberMap`: this map identifies
  the Demazure functor with the fibre over `Λ` of the map from `D_μ` to the functor of lattices.
* `TauCeti.AffineGrassmannian.isFiber_perfectAlgebraWittDemazureResolutionToSchubert`: the same for
  the map `D_μ → Gr_{≤μ}` and a point `Λ` of `Gr_{≤μ}`.

## References

* The construction follows the formalization of the fibres of the truncation maps in
  `TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Truncation`, in particular
  `TauCeti.AffineGrassmannian.wittDemazureResolutionFiberMap` and
  `TauCeti.AffineGrassmannian.isFiber_wittDemazureResolutionFiberMap`.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory Module TensorProduct CommAlgCat TauCeti.CommAlgCat

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe v u

variable {p n : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {k : Type v} [CommRing k]
  {S : PerfectFpAlgCat.{u} p k}
  {Λ : ProjectiveLattice (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj))
    (Fin n → Localization.Away (p : WittVector p S.obj))}
  (hΛ : Λ ≤ standard (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj)) (Fin n))

local notation "𝕎" => WittVector p

/-- The Demazure filtrations of `W(T) ⊗ (W(S)ⁿ ⧸ Λ)` are the points of `D_μ(T)` whose lattice is the
base change of `Λ`. By definition the points of `wittDemazureFunctor` over `T` are the filtrations
for `(wittVector p S.obj).obj T.obj`, which is the ring `W(T)`, on which `W(S)` acts through
`WittVector.map`. -/
private noncomputable def latticeFiberEquiv (T : PerfectFpAlgCat.{u} p S.obj) :
    (wittDemazureFunctor p μ (RelQuotient (standard _ _ _) Λ)).obj T ≃
      {x : DemazureSublattice (Ideal.span {(p : 𝕎 T.obj)}) μ
          (standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n)) //
        x.lattice = Λ.awayNatCastBaseChange (WittVector.map (algebraMap S.obj T.obj))} :=
  DemazureSublattice.fiberAwayNatCastEquiv (WittVector.map (algebraMap S.obj T.obj))
    (awayNatCastBaseChange_standard _) hΛ

/-- `latticeFiberEquiv` is natural. -/
private theorem latticeFiberEquiv_map {T T' : PerfectFpAlgCat.{u} p S.obj} (χ : T ⟶ T')
    (F : (wittDemazureFunctor p μ (RelQuotient (standard _ _ _) Λ)).obj T) :
    (latticeFiberEquiv hΛ T' ((wittDemazureFunctor p μ _).map χ F)).val =
      (latticeFiberEquiv hΛ T F).val.awayNatCastBaseChange
        (WittVector.map (χ.hom.hom : T.obj →+* T'.obj)) (awayNatCastBaseChange_standard _) := by
  have hχ : ((wittVector p S.obj).map χ.hom).hom.toRingHom =
      WittVector.map (χ.hom.hom : T.obj →+* T'.obj) :=
    RingHom.ext fun w ↦ wittVector_map_hom_apply p χ.hom w
  refine Eq.trans ?_ (congrArg (fun f : 𝕎 T.obj →+* 𝕎 T'.obj ↦
    (latticeFiberEquiv hΛ T F).val.awayNatCastBaseChange f (awayNatCastBaseChange_standard _)) hχ)
  rw [wittDemazureFunctor_map_apply]
  -- By definition `(wittVector p S.obj).obj T.obj` is the ring `W(T)`, on which `W(S)` acts through
  -- `WittVector.map`.
  exact DemazureSublattice.coe_fiberAwayNatCastEquiv_map
    (WittVector.map (algebraMap S.obj T.obj)) (awayNatCastBaseChange_standard _) hΛ
    (WittVector.map (algebraMap S.obj T'.obj)) (awayNatCastBaseChange_standard _)
    ((wittVector p S.obj).map χ.hom).hom F

/-- **The fibre over a lattice, mapped to `D_μ`.** Let `Λ ⊆ W(S)ⁿ` be a lattice. Over a perfect
`S`-algebra `T`, a Demazure filtration of `W(T) ⊗ (W(S)ⁿ ⧸ Λ)` goes to the chain of the preimages of
its members in `W(T)ⁿ`
(`TauCeti.AffineGrassmannian.mem_step_wittDemazureResolutionLatticeFiberMap_iff`). -/
noncomputable def wittDemazureResolutionLatticeFiberMap :
    wittDemazureFunctor p μ (RelQuotient (standard _ _ _) Λ) ⟶
      perfectRestrictScalars (algebraMap k S.obj) ⋙
        perfectAlgebraWittDemazureResolution p n μ k where
  app T := ↾fun F ↦ (latticeFiberEquiv hΛ T F).val
  naturality T T' χ := by
    apply ConcreteCategory.hom_ext
    intro F
    -- Restriction of scalars does not change the ring map underlying `χ`.
    exact (latticeFiberEquiv_map hΛ χ F).trans
      (perfectAlgebraWittDemazureResolution_map_apply _ _).symm

/-- On points, `wittDemazureResolutionLatticeFiberMap` is the identification of the Demazure
filtrations of `W(T) ⊗ (W(S)ⁿ ⧸ Λ)` with the points of `D_μ(T)` over the base change of `Λ`. -/
theorem wittDemazureResolutionLatticeFiberMap_app_apply (T : PerfectFpAlgCat.{u} p S.obj)
    (F : (wittDemazureFunctor p μ (RelQuotient (standard _ _ _) Λ)).obj T) :
    (wittDemazureResolutionLatticeFiberMap hΛ).app T F =
      (DemazureSublattice.fiberAwayNatCastEquiv (B' := 𝕎 T.obj)
        (WittVector.map (algebraMap S.obj T.obj)) (awayNatCastBaseChange_standard _) hΛ F).val :=
  -- Both the map and `latticeFiberEquiv` are defined by this equivalence.
  (rfl)

/-- The `i`-th lattice of the chain attached to a Demazure filtration `F` of `W(T) ⊗ (W(S)ⁿ ⧸ Λ)`
consists of the images in `W(T)[1/p]ⁿ` of the elements of `W(T) ⊗ W(S)ⁿ` whose class lies in
`F.N i`. -/
theorem mem_step_wittDemazureResolutionLatticeFiberMap_iff {T : PerfectFpAlgCat.{u} p S.obj}
    {F : ((Ideal.span {(p : 𝕎 S.obj)}).map (algebraMap (𝕎 S.obj)
      ((wittVector p S.obj).obj T.obj))).DemazureFiltration μ
        ((wittVector p S.obj).obj T.obj ⊗[𝕎 S.obj] RelQuotient (standard _ _ _) Λ)}
    {i : ℕ} {v : Fin n → Localization.Away (p : 𝕎 T.obj)} :
    v ∈ DemazureSublattice.step (I := Ideal.span {(p : 𝕎 T.obj)}) (μ := μ)
        (Λ₀ := standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n))
        ((wittDemazureResolutionLatticeFiberMap hΛ).app T F) i ↔
      ∃ z : (wittVector p S.obj).obj T.obj ⊗[𝕎 S.obj] (standard (𝕎 S.obj)
          (Localization.Away (p : 𝕎 S.obj)) (Fin n)).toSubmodule,
        (Submodule.mkQ _).lTensor _ z ∈ F.N i ∧
          (awayNatCastBaseChangeEquiv (B' := 𝕎 T.obj) (WittVector.map (algebraMap S.obj T.obj))
            (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n)) z : Fin n → _) = v :=
  -- By definition the map sends `F` to the value of `fiberAwayNatCastEquiv`, and
  -- `(wittVector p S.obj).obj T.obj` is the ring `W(T)`, on which `W(S)` acts through
  -- `WittVector.map`.
  DemazureSublattice.mem_step_fiberAwayNatCastEquiv_iff
    (WittVector.map (algebraMap S.obj T.obj)) (awayNatCastBaseChange_standard _) hΛ F

/-- **The fibres over lattices are Demazure functors.** For a lattice `Λ ⊆ W(S)ⁿ` over a perfect
`k`-algebra `S`, the fibre over `Λ` of the map from `D_μ` to the functor of Witt vector lattices is
the Demazure functor of the `W(S)`-module `W(S)ⁿ ⧸ Λ`. -/
theorem isFiber_wittDemazureResolutionLatticeFiberMap :
    FunctorOfPoints.Perfect.IsFiber (perfectAlgebraWittDemazureResolutionToLattice p n μ k) Λ
      (wittDemazureResolutionLatticeFiberMap hΛ) where
  -- By definition the map is `latticeFiberEquiv` followed by the inclusion of the subtype.
  injective T := Subtype.val_injective.comp (latticeFiberEquiv hΛ T).injective
  mem_range_iff {T x} := by
    rw [perfectAlgebraWittLatticeFunctor_map_perfectStructureMap,
      perfectAlgebraWittDemazureResolutionToLattice_app_apply]
    exact Set.ext_iff.1 (((latticeFiberEquiv hΛ T).surjective.range_comp Subtype.val).trans
      Subtype.range_val_subtype) x

/-- **The fibres of `D_μ → Gr_{≤μ}` are Demazure functors.** The fibre over a point `Λ` of
`Gr_{≤μ}` with values in a perfect `k`-algebra `S` is the Demazure functor of `W(S)ⁿ ⧸ Λ`. -/
theorem isFiber_perfectAlgebraWittDemazureResolutionToSchubert
    (y : (perfectAlgebraSchubertWittLattice p n μ k).obj S) :
    FunctorOfPoints.Perfect.IsFiber (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y
      (wittDemazureResolutionLatticeFiberMap
        (mem_schubertWittLatticeSubfunctor.1 y.property).1) := by
  let i : perfectAlgebraSchubertWittLattice.{v, u} p n μ k ⟶
      perfectAlgebraWittLatticeFunctor p n k :=
    Functor.whiskerLeft _ (Functor.whiskerLeft _ (schubertWittLatticeSubfunctor p n μ).ι)
  -- By definition whiskering with a functor does not change the components of a natural map, and
  -- the components of `Subfunctor.ι` are the inclusions of subtypes.
  have hi {T} (z : (perfectAlgebraSchubertWittLattice p n μ k).obj T) : i.app T z = z.val := rfl
  have : Mono i := (NatTrans.mono_iff_mono_app _).2 fun T ↦ (mono_iff_injective _).2
    fun z z' h ↦ Subtype.ext ((hi z).symm.trans (h.trans (hi z')))
  refine (FunctorOfPoints.Perfect.IsFiber.comp_mono_iff
    (π := perfectAlgebraWittDemazureResolutionToSchubert p n μ k) (g := y) i).1 ?_
  rw [hi, perfectAlgebraWittDemazureResolutionToSchubert_ι]
  exact isFiber_wittDemazureResolutionLatticeFiberMap _

end TauCeti.AffineGrassmannian
