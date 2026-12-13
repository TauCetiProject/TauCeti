/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.AssociatedBundle.OrbitFiberProduct

/-!
# The minimal-coupling formula of cotangent reduction

Let a Lie group `G` act smoothly, freely and properly on a manifold `Q`, with orbit projection
`ρ : Q → Q ⧸ G` and cotangent moment map `⟨μ(q, p), ξ⟩ = p(ξ_Q(q))`
(`TauCeti.CotangentBundle.momentMap`), and let `c ∈ 𝔤*` be any value, with coadjoint stabilizer
`G_c` and coadjoint orbit `O = G ⧸ G_c`. Cotangent reduction through the orbit fibre product
(`TauCeti.CotangentBundle.orbitFiberProductReducedSpaceDiffeomorph`) identifies the quotient
`W_O ⧸ G` of `W_O = {(z, o) ∈ T*Q × O | μ(z) = Ad*_o c}` with the pullback of `T*(Q ⧸ G)` to the
associated coadjoint-orbit bundle `Q ×_G O`, carrying the Sternberg form. It depends on a
`G_c`-invariant one-form `α` on `Q` pairing every fundamental vector field with `-c`, and it sends
the orbit of `(z, g G_c)` to the covector `p'` at `[π z]` with `g⁻¹ • z + α = p' ∘ dρ` at
`g⁻¹ • π z`, which is computed after moving the covector back to the level `μ⁻¹(c)`.

This file takes `α = ⟨c, A_Q⟩` for a principal connection `A` of the bundle of orbits, read on
`Q` as the `𝔤`-valued one-form `A_Q` with `A_Q(ξ_Q) = -ξ` and `(g • ·)^* A_Q = Ad(g) ∘ A_Q`
(`ProperSMul.orbitConnectionForm`). The equivariance of `A_Q` moves the shift instead of the
covector: the action of `g` pulls `⟨c, A_Q⟩` back to `⟨Ad*_(g⁻¹) c, A_Q⟩`
(`ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm_eq_coadjointRepresentation`), and moving
a covector by `g` amounts to moving the shift back along `g`
(`TauCeti.CotangentBundle.magneticReductionMap_smul_eq_mpullback`). The result is the
**minimal-coupling formula**, read directly at the covector `z = (q, p)` with `μ(z) = Ad*_g c`:

`[(z, g G_c)] ↦ ([q, g G_c], p')`,  `p + ⟨Ad*_g c, A_q⟩ = p' ∘ dρ_q`

(`TauCeti.CotangentBundle.orbitFiberProductReducedSpaceDiffeomorph_mk_of_isConnectionForm`,
`TauCeti.CotangentBundle.lift_orbitFiberProductReducedSpaceDiffeomorph_mk_snd_apply_mfderiv`). The
point `Ad*_g c` of the coadjoint orbit couples the momentum `p` to the connection: the reduced
covector is `p` shifted by the pairing `⟨Ad*_g c, A_q⟩` of the connection with the orbit
point, which is exactly the horizontal part of `p`, and the orbit point itself becomes the fibre
coordinate of `Q ×_G O`. For a coadjoint-fixed `c` the orbit is a point and this is the shift
`p ↦ p + ⟨c, A_q⟩` of magnetic reduction
(`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph`).

## Main results

* `TauCeti.CotangentBundle.orbitFiberProductReducedSpaceDiffeomorph_mk_of_isConnectionForm`:
  the orbit of `(z, g G_c)` goes to the point over `[π z, g G_c]` whose covector is the magnetic
  reduced covector of `z` for the one-form `⟨Ad*_g c, A_Q⟩`.
* `TauCeti.CotangentBundle.lift_orbitFiberProductReducedSpaceDiffeomorph_mk_snd_apply_mfderiv`: the
  reduced covector `p'` satisfies `p'(dρ_q v) = p v + (Ad*_g c)(A_q v)`.

## References

* Shlomo Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proc. Nat. Acad. Sci. U.S.A. 74 (1977), 5253–5254.
* Jerrold E. Marsden and Matthew Perlmutter, *The orbit bundle picture of cotangent bundle
  reduction*, C. R. Math. Acad. Sci. Soc. R. Can. 22 (2000), 33–54.
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  *Hamiltonian Reduction by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, §2.3
  (cotangent bundle reduction, bundle version: the minimal-coupling map).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

section Connection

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
  {c : Module.Dual ℝ (GroupLieAlgebra IG G)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  {κ : Type*} [Fintype κ]
  {A : letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := ProperSMul.orbitRelFiberBundle IG G I Q
    haveI := ProperSMul.contMDiffFiberBundle_orbitRelFiber (I := IG) (G := G) (I' := I) (M := Q)
    SmoothForm (𝓘(ℝ, ProperSMul.QuotientModelSpace EG E).prod IG)
      (ManifoldTotalSpace G (orbitRelFiber G Q)) EG 1}

variable (hA : letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := ProperSMul.orbitRelFiberBundle IG G I Q
    haveI := ProperSMul.contMDiffFiberBundle_orbitRelFiber (I := IG) (G := G) (I' := I) (M := Q)
    PrincipalBundle.IsConnectionForm A)
  (hreg : ∀ z, momentMap IG G z = c → Surjective (h.differential z))
  (hn : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra IG G) = n)
  (d : Lie.EmbeddedLieSubgroupData IG ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) F)
  (b : Basis κ ℝ (GroupLieAlgebra IG G))

/-- **The minimal-coupling map of cotangent reduction.** Let `A` be a connection form of the
bundle of orbits `Q → Q ⧸ G`, read on `Q` as `A_Q`, and let cotangent reduction through the orbit
fibre product be built from the one-form `⟨c, A_Q⟩`. The orbit of `(z, g G_c) ∈ W_O`, for a
covector `z = (q, p)` with `μ(z) = Ad*_g c`, goes to the point over `[q, g G_c] ∈ Q ×_G O` whose
covector at `[q] ∈ Q ⧸ G` is the magnetic reduced covector of `z` for the one-form
`⟨Ad*_g c, A_Q⟩`: the unique covector `p'` with `p + ⟨Ad*_g c, A_q⟩ = p' ∘ dρ_q`
(`TauCeti.CotangentBundle.lift_orbitFiberProductReducedSpaceDiffeomorph_mk_snd_apply_mfderiv`). -/
theorem orbitFiberProductReducedSpaceDiffeomorph_mk_of_isConnectionForm (x : CotangentBundle I Q)
    (g : G)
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
    orbitFiberProductReducedSpaceDiffeomorph h
        (fun _ hg ↦ ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm hA
          (Representation.mem_stabilizer.1 hg))
        (ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA c) hreg hn d b
        (Quotient.mk (MulAction.orbitRel G _) ⟨(x, g), hp⟩) =
      ⟨BalancedProduct.mk G x.proj
          (g : G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c),
        (magneticReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
          (Quotient.mk (MulAction.orbitRel G Q))
          (SmoothForm.mapCoeff (F := EG)
            (LinearMap.toContinuousLinearMap (Lie.coadjointRepresentation ℝ IG G g c))
            (ProperSMul.orbitConnectionForm A)) x).snd⟩ := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.balancedProductQuotientChartedSpace IG I Q
    ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  refine Pullback.totalSpace_ext
    (proj_orbitFiberProductReducedSpaceDiffeomorph_quotientMk hreg hn d b ⟨(x, g), hp⟩) ?_
  rw [orbitFiberProductReducedSpaceDiffeomorph_mk,
    lift_pullbackFibrationReductionMap (ρ := Quotient.mk (MulAction.orbitRel G Q))
      fun q ↦ BalancedProduct.projContinuousMap_mk _ _ q _]
  -- The covector `g⁻¹ • z` lies in the level `μ⁻¹(c)`, where `p + ⟨c, A⟩` is horizontal.
  have hz : momentMap IG G (g⁻¹ • x) = c := (h.components_eq_orbitMap_iff b).1 hp
  rw [momentMap_eq_iff_of_ker_eq (ProperSMul.ker_mfderiv_quotientMk _)
    (ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA c)] at hz
  -- Moving the covector back by `g⁻¹` moves the shift `⟨c, A⟩` to `⟨Ad*_g c, A⟩`.
  rw [magneticReductionMap_smul_eq_mpullback
    (fun q ↦ (MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.2 ⟨g⁻¹, rfl⟩).symm)
    (ProperSMul.isSubmersion_quotientMk.hasRightInverse_mfderiv (by simp))
    ((ProperSMul.contMDiff_quotientMk _).mdifferentiableAt (by simp)) hz,
    ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm_eq_coadjointRepresentation hA, inv_inv]
  -- Both sides are the same covector, over `[q] = p [q, g G_c]`. The `rfl` only unfolds
  -- `Pullback.lift`, which keeps the covector it is given (`Pullback.lift_mk`), and the
  -- `TotalSpace` projections. Neither `rw` nor `simp` with `Pullback.lift_mk` works: the motive
  -- is not type-correct at `implicit` transparency, as `Module.Dual ℝ (GroupLieAlgebra IG G)` and
  -- `EG →ₗ[ℝ] ℝ` agree only after unfolding `GroupLieAlgebra`.
  exact CotangentBundle.ext (by simp) fun _ ↦ rfl

/-- **The minimal-coupling formula of cotangent reduction.** In cotangent reduction through the
orbit fibre product built from the pairing `⟨c, A_Q⟩` with a connection form, the orbit of
`(z, g G_c) ∈ W_O`, for a covector `z = (q, p)` with `μ(z) = Ad*_g c`, goes to a covector `p'` at
`[q] ∈ Q ⧸ G` with

`p'(dρ_q v) = p v + (Ad*_g c)(A_q v)`

for every tangent vector `v` at `q`, that is `p + ⟨Ad*_g c, A_q⟩ = p' ∘ dρ_q`. Its base point is
`[q, g G_c] ∈ Q ×_G O`
(`TauCeti.CotangentBundle.orbitFiberProductReducedSpaceDiffeomorph_mk_of_isConnectionForm`). -/
theorem lift_orbitFiberProductReducedSpaceDiffeomorph_mk_snd_apply_mfderiv (x : CotangentBundle I Q)
    (g : G)
    (hp : ((x, (g : G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)) :
      CotangentBundle I Q × G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c) ∈
        {p | (fun i ↦ momentMap IG G p.1 (b i)) =
          fun i ↦ (Lie.coadjointRepresentation ℝ IG G).orbitMap c p.2 (b i)})
    (v : TangentSpace I x.proj) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    (Pullback.lift (BalancedProduct.projContinuousMap
        (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
        (q := Quotient.mk (MulAction.orbitRel G Q)) (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)
        continuous_quotient_mk')
      (orbitFiberProductReducedSpaceDiffeomorph h
        (fun _ hg ↦ ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm hA
          (Representation.mem_stabilizer.1 hg))
        (ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA c) hreg hn d b
        (Quotient.mk (MulAction.orbitRel G _) ⟨(x, g), hp⟩))).snd
          (mfderiv I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
            (Quotient.mk (MulAction.orbitRel G Q)) x.proj v) =
      x.snd v + Lie.coadjointRepresentation ℝ IG G g c
        ((ProperSMul.orbitConnectionForm A).val x.proj ![v]) := by
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  set c' := Lie.coadjointRepresentation ℝ IG G g c
  -- The covector `z` lies in the level `μ⁻¹(Ad*_g c)`, where `p + ⟨Ad*_g c, A⟩` is horizontal.
  have hc' := ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA c'
  have hz : momentMap IG G x = c' :=
    ((components_eq_orbitMap_iff_apply_eq (p := (x, _)) b).1 hp).trans
      (Representation.orbitMap_mk _ _ g)
  rw [momentMap_eq_iff_of_ker_eq (ProperSMul.ker_mfderiv_quotientMk _) hc'] at hz
  -- The fibres over different base points are all read in the model space, so the vector
  -- `w = dρ_q v` is evaluated along the formula by `congrArg`, not by `rw`.
  set w : ProperSMul.QuotientModelSpace EG E :=
    mfderiv I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) (Quotient.mk (MulAction.orbitRel G Q))
      x.proj v
  refine (congrArg (fun t : TotalSpace (ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
      (fun y : MulAction.orbitRel.Quotient G Q ↦
        TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) y →L[ℝ] ℝ) ↦ t.snd w)
      (congrArg (Pullback.lift _)
        (orbitFiberProductReducedSpaceDiffeomorph_mk_of_isConnectionForm hA hreg hn d b x g
          hp))).trans ((magneticReductionMap_snd_apply_mfderiv
      (ProperSMul.isSubmersion_quotientMk.hasRightInverse_mfderiv (by simp) x.proj) hz v).trans
        ?_)
  rw [SmoothForm.coe_mapCoeff (F := EG) (LinearMap.toContinuousLinearMap c'),
    RoughForm.mapCoeff_apply]
  exact congrArg (x.snd v + ·) (congrFun (LinearMap.coe_toContinuousLinearMap' c') _)

end Connection

end TauCeti.CotangentBundle
