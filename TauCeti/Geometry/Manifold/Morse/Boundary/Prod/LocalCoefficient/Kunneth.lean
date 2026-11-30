/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.LocalCoefficient.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.Algebra.Homology.Semisimple

/-!
# The Künneth theorem for Morse homology with local coefficients

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X` and orientation data `𝔬`, and likewise `g`, `Y`, `𝔬'` on `N`. For local
coefficient systems `L` on `M` and `K` on `N` of modules over a commutative ring `S` whose
twisted Morse boundaries square to zero, the twisted Morse boundary of the separated sum
`f ∘ Prod.fst + g ∘ Prod.snd` with coefficients in the external tensor product `L ⊠ K` squares to
zero as well (`twistedMorseBoundary_comp_twistedMorseBoundary_prod` in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`), so the three Morse complexes with local
coefficients `𝒦` of `(f, X; L)`, `ℒ` of `(g, Y; K)` and `𝒫` of the product are defined
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`). They are cochain complexes in the
cohomological grading `C^{-n} = C_n`.

This file identifies `𝒫` with the tensor product complex `𝒦 ⊗ ℒ`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexTensorIso`): on the summand
`𝒦^p ⊗ ℒ^q` it is the external product of chains `c ⊗ d ↦ c ⊠ d`
(`TauCeti.twistedMorseChainProd`), whose value at `(x, y)` is `c x ⊗ d y`. That it commutes with
the differentials is the product formula `∂ (c ⊠ d) = ∂ c ⊠ d + ε c ⊠ ∂ d` of the twisted boundary
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseBoundary_twistedMorseChainProd`): on a
chain `c` of cohomological degree `p` the parity sign `ε` is the Koszul sign `(-1) ^ p` of the
differential of the tensor product of cochain complexes. That it is an isomorphism in each degree
comes from the equivalence of all chains `C(L) ⊗ C(K) ≃ C(L ⊠ K)`
(`TauCeti.twistedMorseChainProdEquiv`) and the decomposition of chains by Morse index: the part of
cohomological degree `n` of `c ⊠ d` is the sum over `p` of the external products of the part of
`c` of degree `p` and the part of `d` of degree `n - p`.

This is the analogue with local coefficients of the Künneth comparison for integral Morse homology
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexTensorIso`).

Over a semisimple commutative ring `S`, for instance a field, the algebraic Künneth map is an
isomorphism (`HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi`), and
transporting it along `twistedMorseComplexTensorIso` gives the **Künneth isomorphism for Morse
cohomology with local coefficients**

`⨁_{p + q = n} H^p(f, X; L) ⊗ H^q(g, Y; K) ≅ H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); L ⊠ K)`

(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseHomologyKunnethIso`), whose restriction
to each summand is the homology cross product.

The manifolds are taken in `Type` and the fibres of the local systems in the universe of `S`, so
that the chain modules lie in the universe of `S`, where Mathlib's category of `S`-modules is
monoidal.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `twistedMorseComplexTensorIso`: the tensor product of the Morse complexes with coefficients in
  `L` and in `K` is isomorphic to the Morse complex of the product with coefficients in `L ⊠ K`,
  with `twistedMorseComplexTensorIso_hom_f_ιTensorObj_tmul` computing it on `c ⊗ d`.
* `twistedMorseHomologyKunnethIso`: the Künneth isomorphism over a semisimple ring.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product is the tensor
  product of the Morse complexes).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.3 (the Künneth formula).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped ContDiff Manifold TensorProduct

universe u v w

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The terms of the Morse complex with local coefficients, read among all chains -/

section Chains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M]
  [ChartedSpace E M] {f : M → ℝ} {R : Type u} [Ring R]
  {L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}

variable (f L) in
/-- The part of index `-n` of a chain: its values at the critical points of Morse index `-n`, and
zero elsewhere. -/
private def gradingProj (n : ℤ) :
    ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) →ₗ[R]
      ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  LinearMap.pi fun p ↦
    if (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n then LinearMap.proj p else 0

private theorem gradingProj_apply (n : ℤ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    (p : criticalPoints 𝓘(ℝ, E) f) :
    gradingProj f L n c p = if (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n then c p else 0 := by
  unfold gradingProj
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

private theorem gradingProj_mem (n : ℤ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    gradingProj f L n c ∈ twistedMorseGrading f L n :=
  mem_twistedMorseGrading_iff.2 fun p hp ↦ by simp only [gradingProj_apply, hp, ↓reduceIte]

private theorem gradingProj_of_mem {n : ℤ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseGrading f L n) : gradingProj f L n c = c := by
  funext p
  rw [gradingProj_apply]
  split_ifs with hp
  · rfl
  · exact (mem_twistedMorseGrading_iff.1 hc p hp).symm

private theorem gradingProj_of_mem_of_ne {n n' : ℤ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseGrading f L n') (hn : n ≠ n') : gradingProj f L n c = 0 := by
  funext p
  rw [gradingProj_apply]
  split_ifs with hp
  · exact mem_twistedMorseGrading_iff.1 hc p (by omega)
  · rfl

/-- On a chain of cohomological degree `n`, the parity sign `(-1) ^ ind` is the sign `(-1) ^ n`. -/
private theorem neg_one_pow_smul_of_mem {n : ℤ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseGrading f L n) :
    (fun p : criticalPoints 𝓘(ℝ, E) f ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • c p) =
      (n.negOnePow : ℤ) • c := by
  funext p
  by_cases hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n
  · rw [Pi.smul_apply, ← Int.coe_negOnePow_natCast, hp, Int.negOnePow_neg]
  · rw [Pi.smul_apply, mem_twistedMorseGrading_iff.1 hc p hp, smul_zero, smul_zero]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  {hf : IsMorse 𝓘(ℝ, E) f} {𝔬 : MorseOrientation f X}

variable (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)

/-- The term of degree `n` of the Morse complex with coefficients in `L`, read among all chains. -/
private def toChains (n : ℤ) :
    (hX.twistedMorseComplex 𝔬 L hf hsq).X n →ₗ[R]
      ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  (twistedMorseGrading f L n).subtype ∘ₗ (twistedMorseComplexXEquiv hf hsq n).toLinearMap

/-- The part of index `-n` of a chain, as an element of the term of degree `n` of the Morse
complex with coefficients in `L`. -/
private def fromChains (n : ℤ) :
    ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) →ₗ[R]
      (hX.twistedMorseComplex 𝔬 L hf hsq).X n :=
  (twistedMorseComplexXEquiv hf hsq n).symm.toLinearMap ∘ₗ
    (gradingProj f L n).codRestrict _ (gradingProj_mem n)

variable {hsq}

private theorem toChains_injective (n : ℤ) : Function.Injective (toChains hsq n) :=
  Subtype.val_injective.comp (twistedMorseComplexXEquiv hf hsq n).injective

private theorem toChains_mem (n : ℤ) (x : (hX.twistedMorseComplex 𝔬 L hf hsq).X n) :
    toChains hsq n x ∈ twistedMorseGrading f L n :=
  (twistedMorseComplexXEquiv hf hsq n x).property

private theorem toChains_d {n n' : ℤ} (hn : n + 1 = n')
    (x : (hX.twistedMorseComplex 𝔬 L hf hsq).X n) :
    toChains hsq n' (((hX.twistedMorseComplex 𝔬 L hf hsq).d n n').hom x) =
      hX.twistedMorseBoundary 𝔬 L hf (toChains hsq n x) :=
  twistedMorseComplexXEquiv_d_of_add_one_eq hf hsq hn x

private theorem toChains_fromChains (n : ℤ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    toChains hsq n (fromChains hsq n c) = gradingProj f L n c := by
  simp [toChains, fromChains]

private theorem fromChains_toChains (n : ℤ) (x : (hX.twistedMorseComplex 𝔬 L hf hsq).X n) :
    fromChains hsq n (toChains hsq n x) = x :=
  toChains_injective n (by rw [toChains_fromChains, gradingProj_of_mem (toChains_mem n x)])

private theorem fromChains_toChains_of_ne {n n' : ℤ} (hn : n ≠ n')
    (x : (hX.twistedMorseComplex 𝔬 L hf hsq).X n') :
    fromChains hsq n (toChains hsq n' x) = 0 :=
  toChains_injective n (by
    rw [toChains_fromChains, gradingProj_of_mem_of_ne (toChains_mem n' x) hn, map_zero])

end Chains

namespace IsMorseSmale

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℝ, E') ∞ N] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}
  {hX : IsAdaptedPseudoGradient f X} {hY : IsAdaptedPseudoGradient g Y}
  (hXs : hX.IsMorseSmale) (hYs : hY.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hg : IsMorse 𝓘(ℝ, E') g) (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)
  {S : Type w} [CommRing S] (L : LocalCoefficientSystem.{w, 0, w} S (TopCat.of M))
  (K : LocalCoefficientSystem.{w, 0, w} S (TopCat.of N))
  (hsqL : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
  (hsqK : hY.twistedMorseBoundary 𝔬' K hg ∘ₗ hY.twistedMorseBoundary 𝔬' K hg = 0)

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-- The external product of chains with coefficients in `L` and in `K`. -/
local notation "𝔅" =>
  twistedMorseChainProd f g L K (IsAdaptedPseudoGradient.mdifferentiable hX)
    (IsAdaptedPseudoGradient.mdifferentiable hY)

/-- The critical points of the separated sum are the pairs of critical points. -/
local notation "eFG" =>
  criticalPointsCompFstAddCompSndEquiv f g (IsAdaptedPseudoGradient.mdifferentiable hX)
    (IsAdaptedPseudoGradient.mdifferentiable hY)

/-- The Morse complex of `(f, X)` with coefficients in `L`. -/
local notation "𝒦" => twistedMorseComplex hX 𝔬 L hf hsqL

/-- The Morse complex of `(g, Y)` with coefficients in `K`. -/
local notation "ℒ" => twistedMorseComplex hY 𝔬' K hg hsqK

/-- The twisted boundary of the product with coefficients in `L ⊠ K` squares to zero. -/
local notation "hsqP" =>
  twistedMorseBoundary_comp_twistedMorseBoundary_prod hf hg 𝔬 𝔬' L K hXs hYs hsqL hsqK

/-- The Morse complex of the separated sum with the product field, the product orientation data
and coefficients in `L ⊠ K`. -/
local notation "𝒫" =>
  twistedMorseComplex (hX.prod hY) (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (L.externalTensor K) (IsMorse.comp_fst_add_comp_snd_chartedSpaceProd hf hg) hsqP

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ, E') ∞ N]
  [CompactSpace N] [T2Space N] in
include hf hg in
/-- The external product of chains of cohomological degrees `p` and `q` has cohomological degree
`p + q`. -/
private theorem twistedMorseChainProd_mem {hf' : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f}
    {hg' : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ) g} {p q n : ℤ} (h : p + q = n)
    {c : (x : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (x : M))}
    {d : (y : criticalPoints 𝓘(ℝ, E') g) → K.obj (FundamentalGroupoid.mk (y : N))}
    (hc : c ∈ twistedMorseGrading f L p) (hd : d ∈ twistedMorseGrading g K q) :
    twistedMorseChainProd f g L K hf' hg' c d ∈
      twistedMorseGrading (E := E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (L.externalTensor K) n := by
  rw [mem_twistedMorseGrading_iff]
  intro P hP
  obtain ⟨⟨a, b⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f g hf' hg').symm.surjective P
  rw [manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num))] at hP
  rw [twistedMorseChainProd_apply]
  by_cases ha : (manifoldMorseIndex 𝓘(ℝ, E) f a : ℤ) = -p
  -- The fibre of `L ⊠ K` at `(a, b)` is a tensor product only up to unfolding, so its zero is
  -- the zero of the tensor product only by `rfl`.
  · rw [mem_twistedMorseGrading_iff.1 hd b (by push_cast at hP; omega), TensorProduct.tmul_zero]
    rfl
  · rw [mem_twistedMorseGrading_iff.1 hc a ha, TensorProduct.zero_tmul]
    rfl

variable {hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK}

/-! ### The comparison in each degree -/

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The comparison map on the summand `𝒦^p ⊗ ℒ^q`, sending `c ⊗ d` to `c ⊠ d`. -/
private def toProdBilin (p q n : ℤ) (h : p + q = n) :
    (𝒦).X p →ₗ[S] (ℒ).X q →ₗ[S] (𝒫).X n :=
  LinearMap.codRestrict₂ ((𝔅).compl₁₂ (toChains hsqL p) (toChains hsqK q)) (toChains hsqP n)
    (toChains_injective n) fun c d ↦
      ⟨fromChains hsqP n (𝔅 (toChains hsqL p c) (toChains hsqK q d)),
        -- Terms mentioning the product field cannot be rewritten, since its tangent spaces are
        -- those of the product model, so the steps are chained with `Eq.trans`.
        (toChains_fromChains n _).trans (gradingProj_of_mem
          (twistedMorseChainProd_mem hf hg L K h (toChains_mem p c) (toChains_mem q d)))⟩

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The comparison map from the tensor product of the Morse complexes with coefficients in `L` and
in `K` to the Morse complex of the product with coefficients in `L ⊠ K`, in degree `n`. -/
private def toProd (n : ℤ) : (𝒦 ⊗ ℒ).X n ⟶ (𝒫).X n :=
  mapBifunctorDesc fun p q h ↦
    ModuleCat.ofHom (TensorProduct.lift (toProdBilin hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK p q n h))

private theorem toProd_ιTensorObj_apply (p q n : ℤ) (h : p + q = n)
    (z : (𝒦).X p ⊗[S] (ℒ).X q) :
    (toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom ((ιTensorObj 𝒦 ℒ p q n h).hom z) =
      TensorProduct.lift (toProdBilin hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK p q n h) z :=
  congr($(ι_mapBifunctorDesc (K₁ := 𝒦) (K₂ := ℒ) (F := curriedTensor (ModuleCat S))
    (c := ComplexShape.up ℤ) (fun p q h ↦ ModuleCat.ofHom (TensorProduct.lift
      (toProdBilin hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK p q n h))) p q h).hom z)

/-- Read among all chains, the comparison map sends `c ⊗ d` to the external product `c ⊠ d`. -/
private theorem toChains_toProd_ιTensorObj_tmul (p q n : ℤ) (h : p + q = n) (c : (𝒦).X p)
    (d : (ℒ).X q) :
    toChains hsqP n ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
        ((ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d))) =
      𝔅 (toChains hsqL p c) (toChains hsqK q d) := by
  rw [toProd_ιTensorObj_apply, TensorProduct.lift.tmul]
  exact LinearMap.codRestrict₂_apply _ _ _ _ c d

/-- Morphisms out of the tensor product complex in degree `n` agree once they agree on the tensor
products `c ⊗ d` of elements of degrees `p` and `q` with `p + q = n`. -/
private theorem tensor_hom_ext {n : ℤ} {Z : ModuleCat.{w} S} {φ ψ : (𝒦 ⊗ ℒ).X n ⟶ Z}
    (h : ∀ (p q : ℤ) (hpq : p + q = n) (c : (𝒦).X p) (d : (ℒ).X q),
      φ.hom ((ιTensorObj 𝒦 ℒ p q n hpq).hom (c ⊗ₜ[S] d)) =
        ψ.hom ((ιTensorObj 𝒦 ℒ p q n hpq).hom (c ⊗ₜ[S] d))) :
    φ = ψ :=
  mapBifunctor.hom_ext fun p q hpq ↦ ModuleCat.hom_ext <| TensorProduct.ext' fun c d ↦ h p q hpq c d

variable (hf) in
/-- The cohomological degrees `-ind x` of the critical points `x` of `f`, a finite set. -/
private def degreeSet : Finset ℤ :=
  (hf.finite_criticalPoints.image fun x : M ↦ -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)).toFinset

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem neg_mem_degreeSet (x : criticalPoints 𝓘(ℝ, E) f) :
    -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) ∈ degreeSet hf := by
  rw [degreeSet, Set.Finite.mem_toFinset]
  exact ⟨x, x.property, rfl⟩

variable (hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The decomposition of a tensor product of chains by Morse index: `c ⊗ d` goes to the sum over
the degrees `p` of the tensor products of the parts of `c` of degree `p` and of `d` of degree
`n - p`. -/
private def fromTensorChains (n : ℤ) :
    (((x : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (x : M))) ⊗[S]
      ((y : criticalPoints 𝓘(ℝ, E') g) → K.obj (FundamentalGroupoid.mk (y : N)))) →ₗ[S]
      (𝒦 ⊗ ℒ).X n :=
  ∑ p ∈ degreeSet hf, (ιTensorObj 𝒦 ℒ p (n - p) n (by omega)).hom ∘ₗ
    TensorProduct.map (fromChains hsqL p) (fromChains hsqK (n - p))

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The comparison map from the Morse complex of the product with coefficients in `L ⊠ K` to the
tensor product of the Morse complexes, in degree `n`: a chain of the product is written in
`C(L) ⊗ C(K)` and decomposed by Morse index. -/
private def fromProd (n : ℤ) : (𝒫).X n ⟶ (𝒦 ⊗ ℒ).X n :=
  haveI := hf.finite_criticalPoints.to_subtype
  haveI := hg.finite_criticalPoints.to_subtype
  ModuleCat.ofHom <| fromTensorChains hf hg 𝔬 𝔬' L K hsqL hsqK n ∘ₗ
    (twistedMorseChainProdEquiv f g L K hX.mdifferentiable hY.mdifferentiable).symm.toLinearMap ∘ₗ
      toChains hsqP n

/-! ### The comparison is an isomorphism in each degree -/

omit [T2Space M] [IsManifold 𝓘(ℝ, E') ∞ N] [CompactSpace N] [T2Space N] in
include hf hg in
/-- The external product of chains, decomposed by Morse index: the sum over the degrees `p` of
the external products of the parts of `c` of degree `p` and of `d` of degree `n - p` is the part of
`c ⊠ d` of degree `n`. -/
private theorem sum_twistedMorseChainProd_gradingProj {hf' : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f}
    {hg' : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ) g} (n : ℤ)
    (c : (x : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (x : M)))
    (d : (y : criticalPoints 𝓘(ℝ, E') g) → K.obj (FundamentalGroupoid.mk (y : N))) :
    ∑ p ∈ degreeSet hf,
        twistedMorseChainProd f g L K hf' hg' (gradingProj f L p c) (gradingProj g K (n - p) d) =
      DFunLike.coe (gradingProj (E := E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (L.externalTensor K) n)
        (twistedMorseChainProd f g L K hf' hg' c d) := by
  funext P
  obtain ⟨⟨a, b⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv f g hf' hg').symm.surjective P
  refine Eq.trans ?_ (gradingProj_apply n _ _).symm
  rw [manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)),
    twistedMorseChainProd_apply, Finset.sum_apply]
  simp only [twistedMorseChainProd_apply, gradingProj_apply]
  -- Only the degree `p = -ind a` contributes. The sum is taken in the fibre of `L ⊠ K` at
  -- `(a, b)`, which is a tensor product of fibres only up to unfolding, so the summands are named
  -- explicitly and the steps are chained with `Eq.trans`.
  refine (Finset.sum_eq_single_of_mem (f := fun p : ℤ ↦
    (if (manifoldMorseIndex 𝓘(ℝ, E) f a : ℤ) = -p then c a else 0) ⊗ₜ[S]
      (if (manifoldMorseIndex 𝓘(ℝ, E') g b : ℤ) = -(n - p) then d b else 0))
    (-(manifoldMorseIndex 𝓘(ℝ, E) f a : ℤ)) (neg_mem_degreeSet a) fun p _ hp ↦ ?_).trans ?_
  · rw [ite_eq_right (by omega), TensorProduct.zero_tmul]
  · rw [ite_eq_left (by omega)]
    by_cases hab : (manifoldMorseIndex 𝓘(ℝ, E) f a + manifoldMorseIndex 𝓘(ℝ, E') g b : ℤ) = -n
    · rw [ite_eq_left (by omega)]
      exact (ite_eq_left (by push_cast; omega)).symm
    · rw [ite_eq_right (by omega), TensorProduct.tmul_zero]
      exact (ite_eq_right (by push_cast; omega)).symm

/-- Decomposing by Morse index the tensor product of the chains of an element of degree `p` and of
an element of degree `q`, the only part is the summand of degrees `p` and `q`. -/
private theorem ιTensorObj_tmul_fromChains_toChains {p q q' n : ℤ} (h : p + q = n)
    (h' : p + q' = n) (c : (𝒦).X p) (d : (ℒ).X q) :
    (ιTensorObj 𝒦 ℒ p q' n h').hom (c ⊗ₜ[S] fromChains hsqK q' (toChains hsqK q d)) =
      (ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d) := by
  obtain rfl : q' = q := by omega
  rw [fromChains_toChains]

/-- Read among all chains, the comparison map sends the decomposition of `w` by Morse index to the
part of index `-n` of the image of `w` among the chains with coefficients in `L ⊠ K`. -/
private theorem toChains_toProd_fromTensorChains (n : ℤ)
    (w : ((x : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (x : M))) ⊗[S]
      ((y : criticalPoints 𝓘(ℝ, E') g) → K.obj (FundamentalGroupoid.mk (y : N)))) :
    toChains hsqP n ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
        (fromTensorChains hf hg 𝔬 𝔬' L K hsqL hsqK n w)) =
      DFunLike.coe (gradingProj (E := E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (L.externalTensor K) n)
        (TensorProduct.lift 𝔅 w) := by
  induction w using TensorProduct.inductionOn with
  | tmul c d =>
    have hsum : fromTensorChains hf hg 𝔬 𝔬' L K hsqL hsqK n (c ⊗ₜ[S] d) =
        ∑ p ∈ degreeSet hf, (ιTensorObj 𝒦 ℒ p (n - p) n (by omega)).hom
          (fromChains hsqL p c ⊗ₜ[S] fromChains hsqK (n - p) d) := by
      rw [fromTensorChains, LinearMap.sum_apply]
      rfl
    -- Terms mentioning the product field cannot be rewritten, so the steps on the product side
    -- are chained with `Eq.trans`.
    refine (congrArg (fun z ↦ toChains hsqP n
      ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom z)) hsum).trans <|
        (congrArg (toChains hsqP n) (map_sum _ _ _)).trans <| (map_sum _ _ _).trans ?_
    refine (Finset.sum_congr rfl fun p _ ↦ (toChains_toProd_ιTensorObj_tmul _ _ _ _ _ _).trans
      (by rw [toChains_fromChains, toChains_fromChains])).trans ?_
    exact (sum_twistedMorseChainProd_gradingProj (hf := hf) (hg := hg) n c d).trans
      (congrArg _ (TensorProduct.lift.tmul _ _).symm)
  | add x y hx hy =>
    rw [map_add, map_add]
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (by rw [← map_add, ← map_add]))

/-- The comparison map followed by its inverse is the identity on `c ⊗ d`. -/
private theorem fromProd_toProd_ιTensorObj_tmul (p q n : ℤ) (h : p + q = n) (c : (𝒦).X p)
    (d : (ℒ).X q) :
    (fromProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
        ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
          ((ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d))) =
      (ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d) := by
  have := hf.finite_criticalPoints.to_subtype
  have := hg.finite_criticalPoints.to_subtype
  -- The inverse writes `c ⊠ d` back as `c ⊗ d` among all chains, then decomposes it by degree.
  have hE : (twistedMorseChainProdEquiv f g L K hX.mdifferentiable hY.mdifferentiable).symm
      (toChains hsqP n ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
        ((ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d)))) = toChains hsqL p c ⊗ₜ[S] toChains hsqK q d :=
    (LinearEquiv.symm_apply_eq _).2 ((toChains_toProd_ιTensorObj_tmul p q n h c d).trans
      (twistedMorseChainProdEquiv_tmul _ _ _ _).symm)
  refine (congrArg (fromTensorChains hf hg 𝔬 𝔬' L K hsqL hsqK n) hE).trans ?_
  rw [fromTensorChains, LinearMap.sum_apply, Finset.sum_eq_single p]
  -- The summands are maps out of the tensor products of the terms of `𝒦` and `ℒ`, which are
  -- objects of `ModuleCat` whose underlying modules are tensor products only up to unfolding, so
  -- `LinearMap.comp_apply` does not rewrite them; they are compared with `exact` instead.
  · exact (congrArg (fun x ↦ (ιTensorObj 𝒦 ℒ p (n - p) n (by omega)).hom
      (x ⊗ₜ[S] fromChains hsqK (n - p) (toChains hsqK q d))) (fromChains_toChains p c)).trans
        (ιTensorObj_tmul_fromChains_toChains h _ c d)
  · intro p' _ hp'
    exact (congrArg (fun x ↦ (ιTensorObj 𝒦 ℒ p' (n - p') n (by omega)).hom
      (x ⊗ₜ[S] fromChains hsqK (n - p') (toChains hsqK q d)))
        (fromChains_toChains_of_ne hp' c)).trans (by rw [TensorProduct.zero_tmul, map_zero])
  · -- If no critical point of `f` has index `-p`, then `c = 0`.
    intro hp
    have hc : toChains hsqL p c = 0 := funext fun x ↦ by
      by_cases hx : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = -p
      · refine absurd ?_ hp
        rw [show p = -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) by omega]
        exact neg_mem_degreeSet x
      · exact mem_twistedMorseGrading_iff.1 (toChains_mem p c) x hx
    exact (congrArg (fun x ↦ (ιTensorObj 𝒦 ℒ p (n - p) n (by omega)).hom
      (fromChains hsqL p x ⊗ₜ[S] fromChains hsqK (n - p) (toChains hsqK q d))) hc).trans
        (by rw [map_zero, TensorProduct.zero_tmul, map_zero])

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The comparison in degree `n` is an isomorphism. -/
private def degreeIso (n : ℤ) : (𝒦 ⊗ ℒ).X n ≅ (𝒫).X n where
  hom := toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n
  inv := fromProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n
  hom_inv_id := tensor_hom_ext fun p q h c d ↦ by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      using fromProd_toProd_ιTensorObj_tmul p q n h c d
  inv_hom_id := by
    have := hf.finite_criticalPoints.to_subtype
    have := hg.finite_criticalPoints.to_subtype
    refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ toChains_injective n ?_
    -- Among all chains, the composite is the part of degree `n` of `x`, which is `x`.
    have hE :
        (twistedMorseChainProdEquiv f g L K hX.mdifferentiable hY.mdifferentiable).toLinearMap =
          TensorProduct.lift 𝔅 :=
      TensorProduct.ext' fun c d ↦ twistedMorseChainProdEquiv_tmul L K c d
    exact (toChains_toProd_fromTensorChains n _).trans <|
      (congrArg (gradingProj (E := E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (L.externalTensor K) n)
        ((LinearMap.congr_fun hE _).symm.trans (LinearEquiv.apply_symm_apply _ _))).trans
          (gradingProj_of_mem (toChains_mem n x))

/-! ### The comparison commutes with the differentials -/

/-- The comparison maps commute with the differentials. -/
private theorem toProd_comm (n : ℤ) :
    toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n ≫ (𝒫).d n (n + 1) =
      (𝒦 ⊗ ℒ).d n (n + 1) ≫ toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK (n + 1) := by
  refine tensor_hom_ext fun p q h c d ↦ toChains_injective (n + 1) ?_
  -- On the product side, the boundary of `c ⊠ d` is `∂ c ⊠ d + ε c ⊠ ∂ d`, and `ε c = (-1) ^ p c`
  -- for `c` of degree `p`. Terms mentioning the product field cannot be rewritten, since its
  -- tangent spaces are those of the product model, so these steps are chained with `Eq.trans`.
  refine ((toChains_d rfl _).trans <|
    (congrArg _ (toChains_toProd_ιTensorObj_tmul p q n h c d)).trans <|
      hXs.twistedMorseBoundary_twistedMorseChainProd hf hg 𝔬 𝔬' L K hYs _ _).trans ?_
  -- On the tensor product side, the differential on `c ⊗ d` is `d c ⊗ d + (-1) ^ p c ⊗ d d`.
  have hR := congrArg (fun φ ↦ toChains hsqP (n + 1) (φ.hom (c ⊗ₜ[S] d)))
    (ιTensorObj_tensor_d'_assoc 𝒦 ℒ h rfl rfl rfl (toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK (n + 1)))
  refine Eq.trans ?_ hR.symm
  simp only [Preadditive.add_comp, Category.assoc, ModuleCat.hom_add, LinearMap.add_apply,
    Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, map_add, map_zsmul,
    neg_one_pow_smul_of_mem (toChains_mem p c)]
  -- The two terms are compared separately, again by `Eq.trans` on the product side.
  refine congrArg₂ (· + ·) ?_ (congrArg (_ • ·) ?_)
  · exact ((toChains_toProd_ιTensorObj_tmul _ _ _ _ _ d).trans
      (congrArg (fun x ↦ 𝔅 x _) (toChains_d rfl c))).symm
  · exact ((toChains_toProd_ιTensorObj_tmul _ _ _ _ c _).trans
      (congrArg (𝔅 _) (toChains_d rfl d))).symm

/-! ### The tensor product of the Morse complexes with local coefficients -/

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- **The Morse complex of a product with local coefficients is the tensor product of the Morse
complexes.** For Morse–Smale pseudo-gradients `X` on `M` and `Y` on `N`, adapted to Morse functions
`f` and `g`, with orientation data `𝔬` and `𝔬'`, and local coefficient systems `L` on `M` and `K`
on `N` whose twisted Morse boundaries square to zero, the tensor product of the Morse complexes of
`(f, X)` with coefficients in `L` and of `(g, Y)` with coefficients in `K` is isomorphic to the
Morse complex of the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` with the product field `(X, Y)`,
the product orientation data `𝔬.prod 𝔬'` and coefficients in `L ⊠ K`. On `c ⊗ d` it is the
external product `c ⊠ d` of chains
(`twistedMorseComplexTensorIso_hom_f_ιTensorObj_tmul`). -/
def twistedMorseComplexTensorIso : 𝒦 ⊗ ℒ ≅ 𝒫 :=
  Hom.isoOfComponents (degreeIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) <| by
    rintro n _ rfl
    exact toProd_comm n

/-- `twistedMorseComplexTensorIso` sends `c ⊗ d` to the external product `c ⊠ d` of chains, read
among all chains with coefficients in `L ⊠ K`. -/
theorem twistedMorseComplexTensorIso_hom_f_ιTensorObj_tmul (p q n : ℤ) (h : p + q = n)
    (c : (𝒦).X p) (d : (ℒ).X q) :
    (twistedMorseComplexXEquiv (IsMorse.comp_fst_add_comp_snd_chartedSpaceProd hf hg) hsqP n
        ((((twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK).hom.f n).hom
          ((ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d)))) :
        (P : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)) →
          (L.externalTensor K).obj (FundamentalGroupoid.mk (P : M × N))) =
      𝔅 (twistedMorseComplexXEquiv hf hsqL p c) (twistedMorseComplexXEquiv hg hsqK q d) :=
  toChains_toProd_ιTensorObj_tmul p q n h c d

/-! ### The Künneth isomorphism over a semisimple ring -/

section Kunneth

variable [IsSemisimpleRing S]

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- **The Künneth isomorphism for Morse cohomology with local coefficients**
`⨁_{p + q = n} H^p(f, X; L) ⊗ H^q(g, Y; K) ≅ H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); L ⊠ K)`,
over a semisimple commutative ring `S`, for instance a field. It is the algebraic Künneth map of
the Morse complexes with coefficients in `L` and in `K`, induced by the homology cross product,
which is an isomorphism over `S`, followed by the map induced on cohomology by the isomorphism
`twistedMorseComplexTensorIso` of cochain complexes. -/
def twistedMorseHomologyKunnethIso (n : ℤ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (𝒦).homology p) (fun q ↦ (ℒ).homology q) n ≅
      (𝒫).homology n :=
  asIso (homologyKunneth 𝒦 ℒ n) ≪≫
    (homologyFunctor _ _ n).mapIso (twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK)

/-- On the summand `H^p(f, X; L) ⊗ H^q(g, Y; K)`, the Künneth isomorphism is the homology cross
product followed by the map induced by `twistedMorseComplexTensorIso`. -/
@[reassoc (attr := simp)]
theorem ι_twistedMorseHomologyKunnethIso_hom (p q n : ℤ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (𝒦).homology p) (fun q ↦ (ℒ).homology q) p q n h ≫
        (twistedMorseHomologyKunnethIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom =
      homologyCross 𝒦 ℒ p q n h ≫
        homologyMap (twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK).hom n :=
  -- The Künneth isomorphism is by definition the Künneth map followed by the induced map on
  -- cohomology; its defining equation is applied up to unfolding.
  ι_homologyKunneth_assoc 𝒦 ℒ n p q h _

end Kunneth

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
