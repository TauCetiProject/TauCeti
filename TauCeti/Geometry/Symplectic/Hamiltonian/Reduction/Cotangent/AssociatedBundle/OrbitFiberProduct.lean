/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.AssociatedBundle
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Quotient

/-!
# Cotangent reduction through the orbit fibre product

Let a Lie group `G` act smoothly, freely and properly on a manifold `Q`, with orbit projection
`ρ : Q → Q ⧸ G` and cotangent moment map `⟨μ(q, p), ξ⟩ = p(ξ_Q(q))`
(`TauCeti.CotangentBundle.momentMap`), and let `c ∈ 𝔤*` be any value, with coadjoint stabilizer
`G_c` and coadjoint orbit `O = G ⧸ G_c`. The reduced space of `T*Q` at `c` can be presented in two
ways.

* **The orbit model.** The orbit fibre product
  `W_O = {(z, o) ∈ T*Q × O | μ(z) = Ad*_o c}` (`TauCeti.OrbitFiberProduct`) parametrizes the
  preimage `μ⁻¹(O)` of the whole orbit. Its quotient `W_O ⧸ G` by the diagonal action is the
  orbit-reduced space, identified with `μ⁻¹(c) ⧸ G_c` by
  `e [(z, g G_c)] = [g⁻¹ • z]`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientDiffeomorph`), and
  its reduced form `η` is characterized by `π_W^* η = pr_M^* ω - pr_O^* ω_KKS` on `W_O`
  (`existsUnique_isSymplectic_mpullback_quotientMk_orbitFiberProduct_eq_sub`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
* **The Sternberg model.** The pullback of `T*(Q ⧸ G)` to the associated coadjoint-orbit bundle
  `Q ×_G O → Q ⧸ G`, with the Sternberg form, the restriction of `pr₁^* ω + pr₂^* β`, where `β` is
  the two-form on `Q ×_G O` whose pullback along `q ↦ [q, G_c]` is `dα`, for a `G_c`-invariant
  one-form `α` on `Q` pairing every fundamental vector field with `-c`
  (`TauCeti.CotangentBundle.associatedBundleReducedSpaceDiffeomorph`).

This file identifies the two, as the diffeomorphism

`W_O ⧸ G ≃ T*(Q ⧸ G) ×_{Q ⧸ G} (Q ×_G O)`

(`TauCeti.CotangentBundle.orbitFiberProductReducedSpaceDiffeomorph`), the composite of `e` with the
associated-bundle diffeomorphism. Its geometry is read off on the orbit model itself:

* it lies over the natural map `W_O → Q ×_G O`, `(z, o) ↦ [π z, o]`, where `π z` is the base
  point of the covector `z`
  (`TauCeti.CotangentBundle.proj_orbitFiberProductReducedSpaceDiffeomorph_quotientMk`): the
  coadjoint-orbit coordinate of `W_O` becomes the fibre coordinate of the orbit bundle;
* its covector part at `[(z, g G_c)]` is the unique covector `p'` at `[π z] ∈ Q ⧸ G` with
  `g⁻¹ • z + α = p' ∘ dρ` at `g⁻¹ • π z`
  (`TauCeti.CotangentBundle.orbitFiberProductReducedSpaceDiffeomorph_mk`);
* it pulls the Sternberg form back, along the quotient map `π_W : W_O → W_O ⧸ G`, to the
  orbit-reduction form `pr_M^* ω - pr_O^* ω_KKS` of `μ⁻¹(O)`, for the canonical form `ω` of `T*Q`
  and the Kirillov–Kostant–Souriau form `ω_KKS` of `O`
  (`mpullback_orbitFiberProductReducedSpaceDiffeomorph_quotientMk_prod_symplecticForm`, in the
  namespace `TauCeti.CotangentBundle`). Pullback along the surjective submersion `π_W` is injective
  (`TauCeti.SmoothForm.mpullback_injective_of_surjective`), so this identity says that the
  pullback of the Sternberg form along the diffeomorphism satisfies the equation characterizing
  the reduced form `η` of `W_O ⧸ G`.

So the reduced space of cotangent reduction at a value that need not be coadjoint-invariant is the
Sternberg space of the coadjoint-orbit bundle through the orbit model, the form `ω - μ^* ω_KKS` on
`μ⁻¹(O)` becoming the minimal-coupling form `pr₁^* ω + pr₂^* β`. As for the associated-bundle
picture, the statements take as arguments the data `h`, `hreg`, `n` and `d` from which the
Marsden–Weinstein–Meyer theorem builds the atlas of the reduced space, and a basis `b` of `𝔤`
in which the orbit fibre product is cut out.

## Main definitions

* `TauCeti.CotangentBundle.orbitFiberProductReducedSpaceDiffeomorph`: the diffeomorphism from the
  orbit-reduced space `W_O ⧸ G` onto the pullback of `T*(Q ⧸ G)` to `Q ×_G O`.

## Main results

* `TauCeti.CotangentBundle.orbitFiberProductReducedSpaceDiffeomorph_mk`: the formula on
  representatives `(z, g G_c)`.
* `TauCeti.CotangentBundle.proj_orbitFiberProductReducedSpaceDiffeomorph_quotientMk`: the base
  point of the image of `[(z, o)]` is `[π z, o]`.
* `mpullback_orbitFiberProductReducedSpaceDiffeomorph_quotientMk_prod_symplecticForm`: the
  Sternberg form pulls back to `pr_M^* ω - pr_O^* ω_KKS` on the orbit fibre product.

## References

* Jerrold E. Marsden and Matthew Perlmutter, *The orbit bundle picture of cotangent bundle
  reduction*, C. R. Math. Acad. Sci. Soc. R. Can. 22 (2000), 33–54.
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  *Hamiltonian Reduction by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, §1.2
  (orbit reduction) and §2.3 (cotangent bundle reduction, bundle version, and the Sternberg form).
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1 (orbit reduction).
* Shlomo Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proc. Nat. Acad. Sci. U.S.A. 74 (1977), 5253–5254.
-/

public section

noncomputable section

open Bundle Function Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

section OrbitFiberProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] {G : Type*}
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [MulAction G Q]
  [ContMDiffSMul IG I ∞ G Q] [ContMDiffConstSMul I ∞ G Q] [ProperSMul G Q] [IsCancelSMul G Q]
  {h : (symplecticForm I Q).IsEquivariantMomentMap (momentMap IG G)}
  {α : SmoothForm I Q ℝ 1} {c : Module.Dual ℝ (GroupLieAlgebra IG G)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  {κ : Type*} [Fintype κ]
  {hαinv : ∀ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c,
    SmoothForm.mpullback (fun x : Q ↦ g • x) (contMDiff_const_smul g) α = α}
  {hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ}

variable (hreg : ∀ z, momentMap IG G z = c → Surjective (h.differential z))
  (hn : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra IG G) = n)
  (d : Lie.EmbeddedLieSubgroupData IG ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) F)
  (b : Basis κ ℝ (GroupLieAlgebra IG G))

variable (h hαinv hα) in
/-- **Cotangent reduction through the orbit fibre product.** For a free and proper smooth action
of a Lie group `G` on `Q`, a value `c ∈ 𝔤*` with coadjoint stabilizer `G_c` and coadjoint orbit
`O = G ⧸ G_c`, and a `G_c`-invariant one-form `α` on `Q` pairing every fundamental vector field
with `-c`, the quotient `W_O ⧸ G` of the orbit fibre product
`W_O = {(z, o) ∈ T*Q × O | μ(z) = Ad*_o c}` by the diagonal action is diffeomorphic to the pullback
of `T*(Q ⧸ G)` along the projection `[q, o] ↦ [q]` of the associated coadjoint-orbit bundle
`Q ×_G O`. It sends the orbit of `(z, g G_c)` to the point over `[π z, g G_c]` given by the unique
covector `p'` at `[π z] ∈ Q ⧸ G` with `g⁻¹ • z + α = p' ∘ dρ` at `g⁻¹ • π z`
(`TauCeti.CotangentBundle.orbitFiberProductReducedSpaceDiffeomorph_mk`,
`TauCeti.CotangentBundle.proj_orbitFiberProductReducedSpaceDiffeomorph_quotientMk`), and it
carries the Sternberg form to the orbit-reduced form
(`mpullback_orbitFiberProductReducedSpaceDiffeomorph_quotientMk_prod_symplecticForm`).

It is the diffeomorphism `W_O ⧸ G ≃ μ⁻¹(c) ⧸ G_c`, `[(z, g G_c)] ↦ [g⁻¹ • z]`, followed by the
associated-bundle picture of cotangent reduction. The hypotheses `h` and `hreg` hold by
`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap` and
`TauCeti.CotangentBundle.differential_momentMap_surjective`; `n` and `d` only fix the atlas of the
intermediate reduced space `μ⁻¹(c) ⧸ G_c`. -/
def orbitFiberProductReducedSpaceDiffeomorph :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    MulAction.orbitRel.Quotient G
        (OrbitFiberProduct (momentMap IG G : CotangentBundle I Q → _) c b) ≃ₘ⟮
        𝓘(ℝ, ProperSMul.QuotientModelSpace EG (Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) + finrank ℝ
          (Subgroup.QuotientModelSpace IG ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)) -
            finrank ℝ (κ → ℝ)) → ℝ)),
        𝓘(ℝ, ProperSMul.QuotientModelSpace EG (E × Subgroup.QuotientModelSpace IG
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c))).prod
          𝓘(ℝ, ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)⟯
      TotalSpace (ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
        (BalancedProduct.projContinuousMap (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
            (q := Quotient.mk (MulAction.orbitRel G Q)) (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)
            continuous_quotient_mk' *ᵖ
          fun x : MulAction.orbitRel.Quotient G Q ↦
            TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) :=
  haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  letI : T2Space G := IG.t2Space_of_lieGroup ∞
  haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  letI := h.orbitFiberProductMulAction c b
  letI := h.orbitFiberProductQuotientChartedSpace c hreg b
  letI := h.orbitRelQuotientChartedSpace c hreg hn d
  letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
    ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  (h.orbitFiberProductQuotientDiffeomorph hreg b hn d).trans
    (associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d)

/-- The diffeomorphism `W_O ⧸ G ≃ T*(Q ⧸ G) ×_{Q ⧸ G} (Q ×_G O)` sends the orbit of `p ∈ W_O` to
the image under the associated-bundle diffeomorphism of the point `q_W p = [g⁻¹ • z]` of
`μ⁻¹(c) ⧸ G_c`, for `p = (z, g G_c)`. -/
theorem orbitFiberProductReducedSpaceDiffeomorph_quotientMk
    (p : OrbitFiberProduct (momentMap IG G : CotangentBundle I Q → _) c b) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    orbitFiberProductReducedSpaceDiffeomorph h hαinv hα hreg hn d b
        (Quotient.mk (MulAction.orbitRel G _) p) =
      associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d
        (h.orbitFiberProductProj c b p) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.balancedProductQuotientChartedSpace IG I Q
    ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  rw [orbitFiberProductReducedSpaceDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientDiffeomorph_quotientMk]

/-- **The formula for cotangent reduction through the orbit fibre product.** The orbit of
`(z, g G_c) ∈ W_O` goes to the image of `g⁻¹ • z ∈ μ⁻¹(c)` under the fibration reduction map into
the pullback of `T*(Q ⧸ G)` to `Q ×_G O`: the point over `[g⁻¹ • π z, G_c]` given by the unique
covector `p'` at `[π z] ∈ Q ⧸ G` with `g⁻¹ • z + α = p' ∘ dρ` at `g⁻¹ • π z`. -/
theorem orbitFiberProductReducedSpaceDiffeomorph_mk (x : CotangentBundle I Q) (g : G)
    (hp : ((x, (g : G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)) :
      CotangentBundle I Q × G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c) ∈
        {p | (fun i ↦ momentMap IG G p.1 (b i)) =
          fun i ↦ (Lie.coadjointRepresentation ℝ IG G).orbitMap c p.2 (b i)}) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    orbitFiberProductReducedSpaceDiffeomorph h hαinv hα hreg hn d b
        (Quotient.mk (MulAction.orbitRel G _) ⟨(x, g), hp⟩) =
      pullbackFibrationReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (Quotient.mk (MulAction.orbitRel G Q))
        (fun q ↦ BalancedProduct.mk G q
          ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c))
        (BalancedProduct.projContinuousMap (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
          (q := Quotient.mk (MulAction.orbitRel G Q)) (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)
          continuous_quotient_mk') α (g⁻¹ • x) := by
  rw [orbitFiberProductReducedSpaceDiffeomorph_quotientMk,
    SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_mk,
    associatedBundleReducedSpaceDiffeomorph_mk]

/-- **Cotangent reduction through the orbit fibre product lies over `(z, o) ↦ [π z, o]`.** The
orbit of `(z, o) ∈ W_O` goes to a point over `[π z, o] ∈ Q ×_G O`, where `π z` is the base point of
the covector `z`: the coadjoint-orbit coordinate of the orbit fibre product becomes the fibre
coordinate of the associated coadjoint-orbit bundle. -/
@[simp]
theorem proj_orbitFiberProductReducedSpaceDiffeomorph_quotientMk
    (p : OrbitFiberProduct (momentMap IG G : CotangentBundle I Q → _) c b) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    (orbitFiberProductReducedSpaceDiffeomorph h hαinv hα hreg hn d b
        (Quotient.mk (MulAction.orbitRel G _) p)).proj =
      BalancedProduct.mk G p.val.1.proj p.val.2 := by
  obtain ⟨⟨x, o⟩, hp⟩ := p
  induction o using QuotientGroup.induction_on with | H g => ?_
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  simp [orbitFiberProductReducedSpaceDiffeomorph_mk]

/-- Pulling a form back along `[·] ∘ π_W` and the diffeomorphism of this file is pulling it back
along the associated-bundle diffeomorphism and the orbit projection `q_W : W_O → μ⁻¹(c) ⧸ G_c`. -/
private theorem mpullback_comp_quotientMk_orbitFiberProductReducedSpaceDiffeomorph {k : ℕ} :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitFiberProductChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProduct hreg b
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProductQuotient hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    haveI := Subgroup.isManifold_balancedProductQuotient (I := IG) (I' := I) (M := Q)
      (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    haveI := Bundle.Pullback.contMDiffVectorBundle
      (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
      (E := fun x : MulAction.orbitRel.Quotient G Q ↦
        TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞)
      (Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient (I := IG) (I' := I)
        (M := Q) (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
    ∀ S : SmoothForm (𝓘(ℝ, ProperSMul.QuotientModelSpace EG (E × Subgroup.QuotientModelSpace IG
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c))).prod
          𝓘(ℝ, ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ))
        (TotalSpace (ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
          (BalancedProduct.projContinuousMap
              (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
              (q := Quotient.mk (MulAction.orbitRel G Q)) (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)
              continuous_quotient_mk' *ᵖ
            fun x : MulAction.orbitRel.Quotient G Q ↦
              TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ)) ℝ k,
      SmoothForm.mpullback
          (fun p ↦ orbitFiberProductReducedSpaceDiffeomorph h hαinv hα hreg hn d b
            (Quotient.mk (MulAction.orbitRel G _) p))
          ((orbitFiberProductReducedSpaceDiffeomorph h hαinv hα hreg hn d b).contMDiff.comp
            (h.isSubmersion_quotientMk_orbitFiberProduct hreg b).contMDiff) S =
        SmoothForm.mpullback (h.orbitFiberProductProj c b)
          (h.isSubmersion_orbitFiberProductProj hreg hn d b).contMDiff
          (SmoothForm.mpullback (associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d)
            (associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d).contMDiff S) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitFiberProductChartedSpace c hreg b
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  have := h.isManifold_orbitFiberProduct hreg b
  have := h.isManifold_orbitFiberProductQuotient hreg b
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.balancedProductQuotientChartedSpace IG I Q
    ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  have := Subgroup.isManifold_balancedProductQuotient (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  have := Bundle.Pullback.contMDiffVectorBundle
    (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
    (E := fun x : MulAction.orbitRel.Quotient G Q ↦
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞)
    (Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient (I := IG) (I' := I)
      (M := Q) (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
  intro S
  have h1 := SmoothForm.mpullback_mpullback (h.orbitFiberProductProj c b)
    (associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d)
    (h.isSubmersion_orbitFiberProductProj hreg hn d b).contMDiff
    (associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d).contMDiff S
  refine Eq.trans ?_ h1.symm
  have he : (fun p ↦ orbitFiberProductReducedSpaceDiffeomorph h hαinv hα hreg hn d b
      (Quotient.mk (MulAction.orbitRel G _) p)) =
      associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d ∘ h.orbitFiberProductProj c b :=
    funext (orbitFiberProductReducedSpaceDiffeomorph_quotientMk hreg hn d b)
  exact SmoothForm.mpullback_congr
    ((orbitFiberProductReducedSpaceDiffeomorph h hαinv hα hreg hn d b).contMDiff.comp
      (h.isSubmersion_quotientMk_orbitFiberProduct hreg b).contMDiff)
    ((associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d).contMDiff.comp
      (h.isSubmersion_orbitFiberProductProj hreg hn d b).contMDiff) he S

/-- **Cotangent reduction through the orbit fibre product: the symplectic forms.** Let `β` be
the two-form on `Q ×_G O` whose pullback along `q ↦ [q, G_c]` is `dα`
(`Subgroup.existsUnique_mpullback_balancedProductMk_eq_mextDerivₗ`). The diffeomorphism
`W_O ⧸ G ≃ T*(Q ⧸ G) ×_{Q ⧸ G} (Q ×_G O)`, composed with the quotient map `π_W : W_O → W_O ⧸ G`,
pulls the Sternberg form, the restriction of `pr₁^* ω + pr₂^* β` along
`w ↦ (Bundle.Pullback.lift p w, w.proj)` for the bundle projection `p : Q ×_G O → Q ⧸ G`, back to
the orbit-reduction form

`pr_M^* ω - pr_O^* ω_KKS`

on `W_O`, for the canonical symplectic form `ω` of `T*Q`, the Kirillov–Kostant–Souriau form
`ω_KKS` of `O` and the two projections `pr_M (z, o) = z` and `pr_O (z, o) = o`. This is the
equation `π_W^* η = pr_M^* ω - pr_O^* ω_KKS` characterizing the reduced form `η` of the
orbit-reduced space `W_O ⧸ G`
(`existsUnique_isSymplectic_mpullback_quotientMk_orbitFiberProduct_eq_sub`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), for the pullback of the Sternberg form along the
diffeomorphism. -/
theorem mpullback_orbitFiberProductReducedSpaceDiffeomorph_quotientMk_prod_symplecticForm :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitFiberProductChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProduct hreg b
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProductQuotient hreg b
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    haveI := Subgroup.isManifold_balancedProductQuotient (I := IG) (I' := I) (M := Q)
      (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    haveI := Bundle.Pullback.contMDiffVectorBundle
      (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
      (E := fun x : MulAction.orbitRel.Quotient G Q ↦
        TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞)
      (Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient (I := IG) (I' := I)
        (M := Q) (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
    ∀ {β : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace EG (E × Subgroup.QuotientModelSpace IG
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)))
        (BalancedProduct G Q (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c))},
      SmoothForm.mpullback
          (fun q ↦ BalancedProduct.mk G q
            ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c))
          (Subgroup.contMDiff_balancedProductMk_one (I := IG) (I' := I) (M := Q)
            (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)) β =
        mextDerivₗ I 1 α →
      SmoothForm.mpullback
          (fun p ↦ orbitFiberProductReducedSpaceDiffeomorph h hαinv hα hreg hn d b
            (Quotient.mk (MulAction.orbitRel G _) p))
          ((orbitFiberProductReducedSpaceDiffeomorph h hαinv hα hreg hn d b).contMDiff.comp
            (h.isSubmersion_quotientMk_orbitFiberProduct hreg b).contMDiff)
          (SmoothForm.mpullback (fun w ↦
                (Pullback.lift (BalancedProduct.projContinuousMap
                  (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
                  (q := Quotient.mk (MulAction.orbitRel G Q)) (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)
                  continuous_quotient_mk') w, w.proj))
                ((Bundle.Pullback.contMDiff_lift _
                  (Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient (I := IG)
                    (I' := I) (M := Q)
                    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff).prodMk
                  (contMDiff_proj _))
                (SmoothTwoForm.prod (symplecticForm 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
                  (MulAction.orbitRel.Quotient G Q)) β)) =
        SmoothForm.mpullback
              (fun p : OrbitFiberProduct (momentMap IG G : CotangentBundle I Q → _) c b ↦ p.val.1)
              (contMDiff_fst.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff)
              (symplecticForm I Q) -
            SmoothForm.mpullback
              (fun p : OrbitFiberProduct (momentMap IG G : CotangentBundle I Q → _) c b ↦ p.val.2)
              (contMDiff_snd.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff)
              c.coadjointOrbitForm := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitFiberProductChartedSpace c hreg b
  have := h.isManifold_orbitFiberProduct hreg b
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  have := h.isManifold_orbitFiberProductQuotient hreg b
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.balancedProductQuotientChartedSpace IG I Q
    ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  have := Subgroup.isManifold_balancedProductQuotient (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  have := Bundle.Pullback.contMDiffVectorBundle
    (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
    (E := fun x : MulAction.orbitRel.Quotient G Q ↦
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞)
    (Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient (I := IG) (I' := I)
      (M := Q) (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
  intro β hβ
  obtain ⟨η, ⟨-, hη⟩, -⟩ := h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg
    hn d isSymplectic_symplecticForm mpullback_smul_symplecticForm
  refine Eq.trans ?_ ((h.mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub hreg
    hn d b mpullback_smul_symplecticForm η).1 hη)
  have hD := mpullback_associatedBundleReducedSpaceDiffeomorph_prod_symplecticForm (h := h)
    (hαinv := hαinv) (hα := hα) hreg hn d hβ η hη
  rw [← hD]
  exact mpullback_comp_quotientMk_orbitFiberProductReducedSpaceDiffeomorph hreg hn d b _



end OrbitFiberProduct

end TauCeti.CotangentBundle
