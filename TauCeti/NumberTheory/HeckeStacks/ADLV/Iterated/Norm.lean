/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Take
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.TwistedConj
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iterated.Basic
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The unramified norm and iterated spherical affine Deligne–Lusztig loci

Let `σ = φ ^ r` be a power of the Witt vector Frobenius, `b₀, …, b_m ∈ GL_n(W(k)[1/p])` and
`μ₀, …, μ_m : Fin n → ℤ`. The *cyclic spherical locus* consists of the tuples `Λ₀, …, Λ_m` of
lattices over a perfect `k`-algebra such that `Λ_i` and `b_i σ(Λ_{i+1})` are in relative position at
most `μ_i` at every perfect field point, with indices modulo `m + 1`. This file identifies it, as a
functor on perfect `k`-algebras of characteristic `p`, with the iterated spherical locus for the
*norm* `N = b₀ σ(b₁) ⋯ σ ^ m(b_m)`, the bounds `μ_i`, and the Frobenius `σ ^ (m+1)`.

The motivation is an unramified extension `E / F` of degree `m + 1` and the group
`G = Res_{E/F} GL_n`. If `k` contains the residue field of `E`, then after a choice of embedding of
`E` the Witt vectors tensored with the integers of `E` split as a product of `m + 1` copies of
themselves, and the Frobenius `σ` of `F` acts on tuples by `(σ x)_i = σ(x_{i+1})`. Hence a
`G`-lattice is a tuple of lattices, an element `b` of the loop group of `G` is a tuple `b_i`, and
`(b σ(Λ))_i = b_i σ(Λ_{i+1})`, so that the bounded spherical locus of `G` is the cyclic locus. The
Frobenius of `E` is `σ ^ (m+1)`, and `N` is the norm of `b`. The bounds are not twisted by `σ`,
because it fixes the cocharacters of the split diagonal torus. The splitting is not proved here: the
statements are about the cyclic locus.

The isomorphism sends `Λ₀, …, Λ_m` to its *norm chain*, with entries `N_i σ ^ i(Λ_i)` for the
partial norms `N_i = b₀ σ(b₁) ⋯ σ ^ (i-1)(b_{i-1})`, closed up by `N σ ^ (m+1)(Λ₀)`. It works
because `N_{i+1} σ ^ (i+1)(Λ_{i+1})` is the image of `b_i σ(Λ_{i+1})` under the Frobenius twist
`N_i σ ^ i`, and Frobenius twists are bijective and preserve relative positions.

## Main definitions

* `TauCeti.ADLV.wittCyclicSphericalLocus`: the cyclic spherical locus.
* `TauCeti.ADLV.wittPartialNorm`: the partial norms `N_i` of a tuple. The last one is
  `MonoidHom.twistedProd`.
* `TauCeti.ADLV.wittNormChainHom`: the norm chain of a tuple of lattices.
* `TauCeti.ADLV.wittCyclicSphericalLocusIso`: the isomorphism of the cyclic spherical locus with the
  iterated spherical locus for the norm.

## Main results

* `TauCeti.ADLV.preimage_wittNormChainHom_wittIteratedSphericalLocus`: a tuple lies in the cyclic
  locus exactly when its norm chain lies in the iterated locus.
* `TauCeti.ADLV.wittCyclicSphericalLocusIso_hom_comp_ι_comp_π_zero`: the isomorphism preserves the
  lattice `Λ₀`.
* `TauCeti.ADLV.preimage_wittCyclicSphericalLocus_twistedConj`: changing `b` within its twisted
  conjugacy class for the cyclic shift translates the cyclic loci.
* `TauCeti.ADLV.piMap_wittTranslateHom_comp_wittNormChainHom`: the norm chain carries this
  translation by `(h_i)` to the translation by `h₀`. In particular it is equivariant for the
  isomorphism `TauCeti.cyclicShiftStabilizerEquiv` of twisted centralizers.
* `TauCeti.ADLV.nonempty_wittCyclicSphericalLocus_field_iff`: when the bounds are ordered the same
  way, the cyclic locus has a point over a perfect field exactly when the bounded spherical locus
  `X_{≤ Σ μ_i}(N)` for the Frobenius `σ ^ (m+1)` has one.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.3, Proposition 3.3, Lemma 3.5 and Remark 3.6.
-/

public section

open CategoryTheory Limits Matrix

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n r d m : ℕ}
  {S T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

local notation "𝕎" => WittVector p

section Cyclic

variable (r) in
/-- The *cyclic spherical locus* for a tuple `b₀, …, b_{d-1}` in `GL_n(W(k)[1/p])`: the tuples
`Λ₀, …, Λ_{d-1}` of lattices such that `Λ_i` and `b_i σ(Λ_{i+1})` are in relative position at most
`μ i` at every perfect field point, where the indices are read modulo `d`. -/
noncomputable def wittCyclicSphericalLocus (b : Fin d → GL (Fin n) (Localization.Away (p : 𝕎 k)))
    (μ : Fin d → Fin n → ℤ) :
    Subfunctor (FunctorToTypes.pi fun _ : Fin d ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) where
  obj S := {Λ | ∀ i, HasWittRelativePositionLE (μ i) (Λ i)
    (wittFrobeniusTwist r (wittMapGL S.obj (b i)) (Λ (finRotate d i)))}
  map {S T} f Λ hΛ i := by
    rw [FunctorToTypes.pi_map_apply, FunctorToTypes.pi_map_apply, ← map_wittFrobeniusTwist,
      perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
    exact HasWittRelativePositionLE.awayNatCastBaseChange (hΛ i) _

variable {b : Fin d → GL (Fin n) (Localization.Away (p : WittVector p k))}
  {μ μ' : Fin d → Fin n → ℤ}
  {Λ : (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor p n k).obj S}

/-- Unfolds `TauCeti.ADLV.wittCyclicSphericalLocus`. -/
@[simp↓]
theorem mem_wittCyclicSphericalLocus : Λ ∈ (wittCyclicSphericalLocus r b μ).obj S ↔
    ∀ i, HasWittRelativePositionLE (μ i) (Λ i)
      (wittFrobeniusTwist r (wittMapGL S.obj (b i)) (Λ (finRotate d i))) :=
  Iff.rfl

/-- Larger bounds give a larger cyclic locus. -/
theorem wittCyclicSphericalLocus_mono (h : ∀ i, Majorizes (μ i) (μ' i)) :
    wittCyclicSphericalLocus.{w} r b μ ≤ wittCyclicSphericalLocus r b μ' :=
  fun _ _ hΛ i ↦ (mem_wittCyclicSphericalLocus.mp hΛ i).mono (h i)

/-- For one factor, the cyclic spherical locus is the bounded spherical locus. -/
theorem mem_wittCyclicSphericalLocus_one_iff
    {b : Fin 1 → GL (Fin n) (Localization.Away (p : 𝕎 k))} {μ : Fin 1 → Fin n → ℤ}
    {Λ : (FunctorToTypes.pi fun _ : Fin 1 ↦ perfectAlgebraWittLatticeFunctor p n k).obj S} :
    Λ ∈ (wittCyclicSphericalLocus r b μ).obj S ↔
      Λ 0 ∈ (wittBoundedSphericalLocus r (b 0) (μ 0)).obj S := by
  rw [mem_wittCyclicSphericalLocus, Fin.forall_fin_one, mem_wittBoundedSphericalLocus,
    Subsingleton.elim (finRotate 1 0) 0]

/-- **Change of framing.** Let `F` be the cyclic shift along `σ` on `GL_n(W(k)[1/p]) ^ d`. Changing
`b` to its `F`-conjugate `h b F(h)⁻¹` translates the cyclic spherical locus by `h`. -/
theorem preimage_wittCyclicSphericalLocus_twistedConj
    (h : Fin d → GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    (wittCyclicSphericalLocus.{w} r
        (h * b * (cyclicShift (fun _ ↦ wittFrobeniusGL p (Fin n) r k) h)⁻¹) μ).preimage
      (FunctorToTypes.piMap fun i ↦ wittTranslateHom (h i)) = wittCyclicSphericalLocus r b μ := by
  ext S Λ
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_wittCyclicSphericalLocus,
    mem_wittCyclicSphericalLocus]
  refine forall_congr' fun i ↦ ?_
  have hF : cyclicShift (fun _ ↦ wittFrobeniusGL p (Fin n) r k) h i =
      wittFrobeniusGL p (Fin n) r k (h (finRotate d i)) := cyclicShift_apply _ _ _
  simp [hF, wittFrobeniusTwist_twistedConj_smul, -finRotate_apply]

/-- The cyclic spherical locus is closed in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittCyclicSphericalLocus_iff (r : ℕ)
    (b : Fin d → GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin d → Fin n → ℤ)
    (Λ : (FunctorToTypes.pi fun _ : Fin d ↦ perfectAlgebraWittLatticeFunctor p n k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (FunctorToTypes.pi fun _ : Fin d ↦
          perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
            (wittCyclicSphericalLocus r b μ).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  choose I hI using fun i ↦ exists_ideal_hasWittRelativePositionLE_iff (μ i) (Λ i)
    (wittFrobeniusTwist r (wittMapGL S.obj (b i)) (Λ (finRotate d i)))
  refine ⟨⨆ i, I i, fun {T} f ↦ ?_⟩
  rw [iSup_le_iff, mem_wittCyclicSphericalLocus]
  refine forall_congr' fun i ↦ ?_
  rw [FunctorToTypes.pi_map_apply, FunctorToTypes.pi_map_apply, ← map_wittFrobeniusTwist,
    perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply]
  exact hI i T.property.natCast_eq_zero (f.hom.hom : S.obj →+* T.obj)

end Cyclic

section NormChain

variable (r) in
/-- The *partial norms* `N_i = b₀ σ(b₁) ⋯ σ ^ (i-1)(b_{i-1})` of a tuple `b₀, …, b_{d-1}`. -/
noncomputable def wittPartialNorm (b : Fin d → GL (Fin n) (Localization.Away (p : 𝕎 k)))
    (i : Fin (d + 1)) : GL (Fin n) (Localization.Away (p : 𝕎 k)) :=
  (wittFrobeniusGL p (Fin n) r k).twistedProd (Fin.take i i.is_le b)

/-- The empty partial norm is `1`. -/
@[simp]
theorem wittPartialNorm_zero (b : Fin d → GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittPartialNorm r b 0 = 1 := by
  simp [wittPartialNorm]

/-- The recursion `N_{i+1} = N_i σ ^ i(b_i)` of the partial norms. -/
theorem wittPartialNorm_succ (b : Fin d → GL (Fin n) (Localization.Away (p : 𝕎 k))) (i : Fin d) :
    wittPartialNorm r b i.succ =
      wittPartialNorm r b i.castSucc * wittFrobeniusGL p (Fin n) (r * i) k (b i) := by
  simp only [wittPartialNorm, Fin.val_succ, Fin.val_castSucc, ← iterate_wittFrobeniusGL]
  rw [Fin.take_succ_eq_snoc _ i.is_lt, MonoidHom.twistedProd_snoc]

/-- The last partial norm is the norm `b₀ σ(b₁) ⋯ σ ^ (d-1)(b_{d-1})`. -/
@[simp]
theorem wittPartialNorm_last (b : Fin d → GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittPartialNorm r b (Fin.last d) = (wittFrobeniusGL p (Fin n) r k).twistedProd b := by
  simp [wittPartialNorm]

variable (r) in
/-- The *norm chain* `Λ₀, N₁ σ(Λ₁), …, N_m σ ^ m(Λ_m), N_{m+1} σ ^ (m+1)(Λ₀)` of a tuple of
lattices `Λ₀, …, Λ_m`, for the partial norms `N_i` of `b`. -/
noncomputable def wittNormChainHom (b : Fin (m + 1) → GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    (FunctorToTypes.pi fun _ : Fin (m + 1) ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k) ⟶
      FunctorToTypes.pi fun _ : Fin (m + 2) ↦ perfectAlgebraWittLatticeFunctor p n k :=
  FunctorToTypes.piReindex _ (Fin.snoc id 0 : Fin (m + 2) → Fin (m + 1)) ≫
    FunctorToTypes.piMap fun i ↦ wittFrobeniusTwistHom (r * i) (wittPartialNorm r b i)

variable {b : Fin (m + 1) → GL (Fin n) (Localization.Away (p : WittVector p k))}
  {μ : Fin (m + 1) → Fin n → ℤ}
  (Λ : (FunctorToTypes.pi fun _ : Fin (m + 1) ↦ perfectAlgebraWittLatticeFunctor p n k).obj S)

private theorem wittNormChainHom_app_apply (i : Fin (m + 2)) :
    (wittNormChainHom r b).app S Λ i = wittFrobeniusTwist (r * i)
      (wittMapGL S.obj (wittPartialNorm r b i))
        (Λ ((Fin.snoc id 0 : Fin (m + 2) → Fin (m + 1)) i)) := by
  rw [wittNormChainHom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    FunctorToTypes.piMap_app_apply, wittFrobeniusTwistHom_app_apply,
    FunctorToTypes.piReindex_app_apply]

/-- The entry `N_i σ ^ i(Λ_i)` of the norm chain. -/
theorem wittNormChainHom_app_castSucc (i : Fin (m + 1)) :
    (wittNormChainHom r b).app S Λ i.castSucc =
      wittFrobeniusTwist (r * i) (wittMapGL S.obj (wittPartialNorm r b i.castSucc)) (Λ i) := by
  rw [wittNormChainHom_app_apply, Fin.snoc_castSucc, id_eq, Fin.val_castSucc]

/-- The norm chain starts with the lattice `Λ₀`. -/
@[simp]
theorem wittNormChainHom_app_zero : (wittNormChainHom r b).app S Λ 0 = Λ 0 := by
  rw [← Fin.castSucc_zero, wittNormChainHom_app_castSucc]
  simp

/-- The norm chain ends with `N σ ^ (m+1)(Λ₀)`, for the norm `N` of `b`. -/
@[simp]
theorem wittNormChainHom_app_last :
    (wittNormChainHom r b).app S Λ (Fin.last (m + 1)) = wittFrobeniusTwist (r * (m + 1))
      (wittMapGL S.obj ((wittFrobeniusGL p (Fin n) r k).twistedProd b)) (Λ 0) := by
  rw [wittNormChainHom_app_apply, Fin.snoc_last, wittPartialNorm_last, Fin.val_last]

/-- The entry of the norm chain after `N_i σ ^ i(Λ_i)` is `N_i σ ^ i(b_i σ(Λ_{i+1}))`. -/
theorem wittNormChainHom_app_succ (i : Fin (m + 1)) :
    (wittNormChainHom r b).app S Λ i.succ =
      wittFrobeniusTwist (r * i) (wittMapGL S.obj (wittPartialNorm r b i.castSucc))
        (wittFrobeniusTwist r (wittMapGL S.obj (b i)) (Λ (finRotate (m + 1) i))) := by
  rw [wittNormChainHom_app_apply, wittFrobeniusTwist_wittFrobeniusTwist, wittPartialNorm_succ,
    map_mul, wittMapGL_wittFrobeniusGL, Fin.val_succ, mul_add_one, finRotate_apply]
  congr 2
  exact Fin.snoc_self_zero_succ id i

/-- **The norm comparison.** The norm chain of a tuple lies in the iterated spherical locus for the
norm `N` of `b` and the Frobenius `σ ^ (m+1)` exactly when the tuple lies in the cyclic spherical
locus for `b` and `σ`. -/
theorem preimage_wittNormChainHom_wittIteratedSphericalLocus :
    (wittIteratedSphericalLocus.{w} (r * (m + 1)) ((wittFrobeniusGL p (Fin n) r k).twistedProd b)
        μ).preimage (wittNormChainHom r b) = wittCyclicSphericalLocus r b μ := by
  ext S Λ
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_wittIteratedSphericalLocus,
    mem_wittCyclicSphericalLocus, wittNormChainHom_app_zero, wittNormChainHom_app_last,
    and_iff_left rfl]
  refine forall_congr' fun i ↦ ?_
  rw [wittNormChainHom_app_castSucc, wittNormChainHom_app_succ,
    hasWittRelativePositionLE_wittFrobeniusTwist_iff]

/-- The norm chain determines the tuple: the Frobenius twists are bijective. -/
theorem wittNormChainHom_app_injective :
    Function.Injective ((wittNormChainHom.{w} r b).app S) := fun Λ Λ' h ↦ funext fun i ↦ by
  have := S.property.perfectRing
  have hi := congrFun h i.castSucc
  rw [wittNormChainHom_app_castSucc, wittNormChainHom_app_castSucc] at hi
  exact (wittFrobeniusTwist_bijective S.property.natCast_eq_zero _ _).1 hi

/-- Every iterated chain for the norm of `b` is the norm chain of a tuple. -/
theorem wittIteratedSphericalLocus_le_range_wittNormChainHom :
    wittIteratedSphericalLocus.{w} (r * (m + 1)) ((wittFrobeniusGL p (Fin n) r k).twistedProd b) μ ≤
      Subfunctor.range (wittNormChainHom r b) := by
  intro S Γ hΓ
  have := S.property.perfectRing
  obtain ⟨Λ, hcast⟩ : ∃ Λ, ∀ i : Fin (m + 1),
      (wittNormChainHom r b).app S Λ i.castSucc = Γ i.castSucc := by
    choose Λ hΛ using fun i : Fin (m + 1) ↦ (wittFrobeniusTwist_bijective
      S.property.natCast_eq_zero (r * i) (wittMapGL S.obj (wittPartialNorm r b i.castSucc))).2
        (Γ i.castSucc)
    exact ⟨Λ, fun i ↦ (wittNormChainHom_app_castSucc _ i).trans (hΛ i)⟩
  refine ⟨Λ, funext fun i ↦ ?_⟩
  induction i using Fin.lastCases with
  | last =>
    rw [wittNormChainHom_app_last, ← (mem_wittIteratedSphericalLocus.mp hΓ).2,
      ← wittNormChainHom_app_zero (r := r) (b := b) Λ, ← Fin.castSucc_zero, hcast]
  | cast i => exact hcast i

variable (r b μ) in
/-- **The unramified norm and iterated loci.** The norm chain is an isomorphism from the cyclic
spherical locus for `b` and `σ` to the iterated spherical locus for the norm of `b` and
`σ ^ (m+1)`. -/
noncomputable def wittCyclicSphericalLocusIso :
    (wittCyclicSphericalLocus.{w} r b μ).toFunctor ≅ (wittIteratedSphericalLocus (r * (m + 1))
      ((wittFrobeniusGL p (Fin n) r k).twistedProd b) μ).toFunctor :=
  let f := Subfunctor.lift ((wittCyclicSphericalLocus.{w} r b μ).ι ≫ wittNormChainHom r b)
    (G := wittIteratedSphericalLocus (r * (m + 1))
      ((wittFrobeniusGL p (Fin n) r k).twistedProd b) μ) <| by
    rw [Subfunctor.range_comp, Subfunctor.range_ι, Subfunctor.image_le_iff,
      preimage_wittNormChainHom_wittIteratedSphericalLocus]
  -- The component of `f` at `S` is the norm chain map, by definition of `Subfunctor.lift`.
  have : IsIso f := (NatTrans.isIso_iff_isIso_app _).mpr fun S ↦ (isIso_iff_bijective _).mpr
    ⟨fun Λ Λ' h ↦ Subtype.ext (wittNormChainHom_app_injective (congrArg Subtype.val h)),
      fun Γ ↦ by
        obtain ⟨Λ, hΛ⟩ := wittIteratedSphericalLocus_le_range_wittNormChainHom S Γ.property
        refine ⟨⟨Λ, ?_⟩, Subtype.ext hΛ⟩
        rw [← preimage_wittNormChainHom_wittIteratedSphericalLocus, Subfunctor.preimage_obj,
          Set.mem_preimage, hΛ]
        exact Γ.property⟩
  asIso f

/-- The isomorphism sends a tuple to its norm chain. -/
@[reassoc (attr := simp)]
theorem wittCyclicSphericalLocusIso_hom_comp_ι :
    (wittCyclicSphericalLocusIso.{w} r b μ).hom ≫ Subfunctor.ι _ =
      (wittCyclicSphericalLocus r b μ).ι ≫ wittNormChainHom r b := by
  rw [wittCyclicSphericalLocusIso, asIso_hom, Subfunctor.lift_ι]

/-- The value of the isomorphism at a tuple is its norm chain. The lemma is tagged `simp↓` because
`simp` otherwise first rewrites the type of the tuple, and then the lemma does not apply. -/
@[simp↓]
theorem coe_wittCyclicSphericalLocusIso_hom_app
    (Λ : (wittCyclicSphericalLocus r b μ).toFunctor.obj S) :
    ((wittCyclicSphericalLocusIso r b μ).hom.app S Λ).val = (wittNormChainHom r b).app S Λ.val := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (wittCyclicSphericalLocusIso_hom_comp_ι (r := r) (b := b) (μ := μ)) S) Λ
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, Subfunctor.ι_app, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk] using h

/-- The isomorphism preserves the lattice of index `0`. -/
@[reassoc]
theorem wittCyclicSphericalLocusIso_hom_comp_ι_comp_π_zero :
    (wittCyclicSphericalLocusIso.{w} r b μ).hom ≫ Subfunctor.ι _ ≫ FunctorToTypes.pi.π _ 0 =
      (wittCyclicSphericalLocus r b μ).ι ≫ FunctorToTypes.pi.π _ 0 := by
  rw [wittCyclicSphericalLocusIso_hom_comp_ι_assoc]
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦ ?_)
  simp

/-- The partial norms of the `F`-conjugate `h b F(h)⁻¹`, for the cyclic shift `F` along `σ`. -/
theorem wittPartialNorm_twistedConj (h : Fin (m + 1) → GL (Fin n) (Localization.Away (p : 𝕎 k)))
    (i : Fin (m + 2)) :
    wittPartialNorm r (h * b * (cyclicShift (fun _ ↦ wittFrobeniusGL p (Fin n) r k) h)⁻¹) i =
      h 0 * wittPartialNorm r b i * (wittFrobeniusGL p (Fin n) (r * i) k
        (h ((Fin.snoc id 0 : Fin (m + 2) → Fin (m + 1)) i)))⁻¹ := by
  let σ : Monoid.End (GL (Fin n) (Localization.Away (p : 𝕎 k))) := wittFrobeniusGL p (Fin n) r k
  -- Continue `h` by `h 0` and cut it off after the entry `i`, so that the factors telescope.
  let ζ (j : Fin (i + 1)) : Fin (m + 1) :=
    (Fin.snoc id 0 : Fin (m + 2) → Fin (m + 1)) (j.castLE i.is_lt)
  have hζ (j : Fin i) : ζ j.castSucc = j.castLE i.is_le :=
    Fin.snoc_castSucc (α := fun _ ↦ Fin (m + 1)) 0 id (j.castLE i.is_le)
  have hζ' (j : Fin i) : ζ j.succ = finRotate (m + 1) (j.castLE i.is_le) :=
    (Fin.snoc_self_zero_succ id (j.castLE i.is_le)).trans (finRotate_apply _).symm
  have hζ₀ : ζ 0 = 0 := Fin.snoc_apply_zero _ _
  have key := familyTwistedProd_mul_mul_map_inv (fun _ ↦ σ) (h ∘ ζ) (Fin.take i i.is_le b)
  simp only [Monoid.End.familyTwistedProd_const, Fin.partialProd_const, Function.comp_apply, hζ,
    hζ', hζ₀, Fin.val_last, Monoid.End.coe_pow] at key
  rw [← iterate_wittFrobeniusGL]
  refine Eq.trans (congrArg σ.twistedProd (funext fun j ↦ ?_)) key
  rw [Fin.take_apply, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply]
  exact congrArg (_ * ·⁻¹) (cyclicShift_apply _ _ _)

/-- **Compatibility with changes of framing.** The norm chain carries the translation of `Λ_i` by
`h_i`, for each `i`, to the translation of all the lattices of the chain by `h₀`. -/
theorem piMap_wittTranslateHom_comp_wittNormChainHom
    (h : Fin (m + 1) → GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    FunctorToTypes.piMap (fun i ↦ wittTranslateHom.{w} (h i)) ≫
        wittNormChainHom r
          (h * b * (cyclicShift (fun _ ↦ wittFrobeniusGL p (Fin n) r k) h)⁻¹) =
      wittNormChainHom r b ≫ FunctorToTypes.piMap fun _ ↦ wittTranslateHom (h 0) := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦ funext fun i ↦ ?_)
  simp [wittNormChainHom_app_apply, wittPartialNorm_twistedConj,
    wittFrobeniusTwist_twistedConj_smul]

end NormChain

section Field

variable {K : Type w} [Field K] [Algebra k K]
  {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}
  {b : Fin (m + 1) → GL (Fin n) (Localization.Away (p : WittVector p k))}
  {μ : Fin (m + 1) → Fin n → ℤ}

/-- **Nonemptiness.** When the bounds are ordered the same way, the cyclic spherical locus for `b`
has a point over a perfect field exactly when the bounded spherical locus `X_{≤ Σ μ_i}(N)` has one,
for the norm `N` of `b` and the Frobenius `σ ^ (m+1)`. -/
theorem nonempty_wittCyclicSphericalLocus_field_iff
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    ((wittCyclicSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty ↔
      ((wittBoundedSphericalLocus (r * (m + 1)) ((wittFrobeniusGL p (Fin n) r k).twistedProd b)
        (∑ i, μ i)).obj ⟨CommAlgCat.of k K, hK⟩).Nonempty := by
  rw [← nonempty_wittIteratedSphericalLocus_field_iff hμ, ← Set.nonempty_coe_sort,
    ← Set.nonempty_coe_sort]
  exact ((wittCyclicSphericalLocusIso r b μ).app ⟨CommAlgCat.of k K, hK⟩).toEquiv.nonempty_congr

end Field

end TauCeti.ADLV
