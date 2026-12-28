/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Image
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Topology
import TauCeti.AlgebraicTopology.UniversalCover.FiniteGeneration
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.Algebra.Pi
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.EquivariantLift
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.UniversalCover
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CoveringLift
import TauCeti.Geometry.Manifold.GroupAction.EquivariantFamily
import TauCeti.Geometry.Manifold.IsManifold.Pi

/-!
# The moduli spaces of flat connections are homeomorphic to the representation loci

Let `P → B` be a smooth principal `G`-bundle over a compact connected manifold without boundary, and
let `y₀` be a point of `P` over `b₀`. The holonomy at `y₀` descends to continuous bijections

`framedFlatModuli y₀ → framedRepresentationLocus y₀ ⊆ Hom(π₁(B, b₀), G)`,
`flatModuli → representationLocus ⊆ Hom(π₁(B, b₀), G) / G`

from the framed and the unbased moduli space of flat connections onto the representations whose flat
bundle is isomorphic to `P`, framed and up to conjugation
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomyEquiv`,
`TauCeti.PrincipalBundle.flatModuliHolonomyEquiv`). This file proves that both are homeomorphisms
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomyHomeomorph`,
`TauCeti.PrincipalBundle.flatModuliHolonomyHomeomorph`), and that the two loci are open, so that
representations in a connected set have isomorphic flat bundles
(`IsPreconnected.exists_diffeomorph_flatBundleCore`). The flat connection forms have the weak
Whitney topology, of uniform convergence of all derivatives on compact sets, the homomorphisms the
topology of pointwise convergence, and the quotients the quotient topologies. The statements concern
the whole moduli spaces, including the classes of reducible connections, and `G` is an arbitrary
finite-dimensional Lie group.

**Proof.** The point is that the holonomy representation is an open function of the flat connection
(`TauCeti.PrincipalBundle.isOpenMap_flatHolonomy`). Let `A₀` be a flat connection with
holonomy `ρ₀`, and `s` its horizontal lift of the universal cover `X` of `B` to `P`, so that
`s (γ • a) = s a · ρ₀(γ)⁻¹`. For a representation `ρ` near `ρ₀` there is a smooth map `F_ρ : X → G`
with `F_ρ (γ • a) = ρ₀(γ) F_ρ(a) ρ(γ)⁻¹`, equal to `1` for `ρ = ρ₀` and depending smoothly on the
values of `ρ` at finitely many generators of `π₁(B, b₀)`
(`IsQuotientCoveringMap.exists_family_apply_smul_eq`,
`TauCeti.UniversalCover.fg_fundamentalGroup_of_compactSpace`). Then `a ↦ s a · F_ρ(a)` has the
equivariance of `ρ`, so it is horizontal for a flat connection `A_ρ` on `P` with holonomy `ρ`
(`TauCeti.PrincipalBundle.exists_flatHolonomy_eq`). Locally `A_ρ` is the pullback of the
Maurer–Cartan form of `G` by a function depending smoothly on the same finitely many values, so that
`A_ρ` tends to `A₀` as `ρ` tends to `ρ₀`
(`TauCeti.PrincipalBundle.exists_tendsto_flatHolonomy_eq`).

## Main definitions

* `TauCeti.PrincipalBundle.framedFlatModuliHolonomyHomeomorph`,
  `TauCeti.PrincipalBundle.flatModuliHolonomyHomeomorph`: the holonomy maps as homeomorphisms of the
  moduli spaces of flat connections onto the representation loci.

## Main results

* `TauCeti.PrincipalBundle.exists_tendsto_flatHolonomy_eq`: flat connections near a given one with
  prescribed holonomy near the given holonomy.
* `TauCeti.PrincipalBundle.isOpenMap_flatHolonomy`: the holonomy representation is an
  open function of the flat connection.
* `TauCeti.PrincipalBundle.isOpenEmbedding_framedFlatModuliHolonomy`,
  `TauCeti.PrincipalBundle.isOpenEmbedding_flatModuliHolonomy`: the holonomy maps of
  the moduli spaces are open embeddings.
* `TauCeti.PrincipalBundle.isOpen_framedRepresentationLocus`,
  `TauCeti.PrincipalBundle.isOpen_representationLocus`: the representation loci are open.
* `IsPreconnected.exists_diffeomorph_flatBundleCore`: representations in a preconnected set have
  isomorphic flat bundles.
* `IsPreconnected.conjugacyClass_mem_representationLocus`: a preconnected set of representations
  with one conjugacy class in the representation locus has all of them there.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (flat connections modulo gauge and
  representations of the fundamental group modulo conjugation).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 and Lemma 2.4
  (the homeomorphisms between the moduli spaces and the spaces of representations).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set Topology TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney TauCeti.PointwiseTopology

namespace TauCeti.PrincipalBundle

open TauCeti.UniversalCover

/-! ### Twists by deformations of the holonomy -/

section Twist

variable {B G EB HB EG HG : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] {b₀ : B}
  [PathConnectedSpace B] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EB] [IG.Boundaryless]

/-- Every homomorphism `ρ₀ : π₁(B, b₀) →* G` has a finite set `S` of elements of `π₁(B, b₀)` and a
family of maps `F c` from the universal cover to `G`, for `c : S → G`, jointly smooth near the tuple
`c₀` of the values of `ρ₀`, with `F c₀ = 1`, such that for the tuple `c` of values of a
homomorphism `ρ` the map `F c` is `1` at the constant path, satisfies
`F c (δ • a) = ρ₀ δ * F c a * (ρ δ)⁻¹` and is smooth if `ρ` is close to `ρ₀`. -/
private theorem exists_twist (ρ₀ : FundamentalGroup B b₀ →* G) :
    ∃ (S : Finset (FundamentalGroup B b₀)) (F : (S → G) → UniversalCover b₀ → G),
      (∀ e, ∀ᶠ q in 𝓝 ((fun s ↦ ρ₀ s : S → G), e),
        ContMDiffAt ((ModelWithCorners.pi fun _ : S ↦ IG).prod IB) IG ∞ (uncurry F) q) ∧
      (∀ e, F (fun s ↦ ρ₀ s) e = 1) ∧
      (∀ ρ : FundamentalGroup B b₀ →* G, F (fun s ↦ ρ s) (basepointLift b₀) = 1 ∧
        ∀ δ e, F (fun s ↦ ρ s) (δ • e) = ρ₀ δ * F (fun s ↦ ρ s) e * (ρ δ)⁻¹) ∧
      ∀ᶠ ρ in 𝓝 ρ₀, ContMDiff IB IG ∞ (F fun s ↦ ρ s) := by
  have hp := UniversalCover.isQuotientCoveringMap (x₀ := b₀)
  obtain ⟨T, hT, hTf⟩ := Group.fg_iff.1 (UniversalCover.fg_fundamentalGroup_of_compactSpace b₀)
  set S := hTf.toFinset
  have hsurj : Surjective (FreeGroup.lift ((↑) : S → FundamentalGroup B b₀)) :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.2 (by simpa [S] using hT)
  have hR (ρ : FundamentalGroup B b₀ →* G) (γ) :
      FreeGroup.lift (fun s : S ↦ ρ s) (surjInv hsurj γ) = ρ γ := by
    have h : FreeGroup.lift (fun s : S ↦ ρ s) = ρ.comp (FreeGroup.lift (↑)) := by ext; simp
    rw [h, MonoidHom.comp_apply]
    exact congrArg ρ (surjInv_eq hsurj γ)
  obtain ⟨F, hF, hF₀, hFρ, hsm⟩ := hp.exists_family_apply_smul_eq (IB := IB) (IE := IB) (IG := IG)
    (IC := ModelWithCorners.pi fun _ : S ↦ IG)
    (R := fun c γ ↦ FreeGroup.lift c (surjInv hsurj γ)) (c₀ := fun s : S ↦ ρ₀ s) (hR ρ₀)
    (fun γ ↦ FreeGroup.contMDiff_lift_apply _) (UniversalCover.contMDiff_proj b₀)
    (basepointLift b₀ : UniversalCover b₀)
  have hc : Continuous fun (ρ : FundamentalGroup B b₀ →* G) (s : S) ↦ ρ s :=
    continuous_pi fun s ↦ PointwiseTopology.continuous_eval _
  exact ⟨S, F, hF, hF₀, fun ρ ↦ hFρ _ ρ (hR ρ),
    ((hc.tendsto ρ₀).eventually hsm).mono fun ρ hρ ↦ hρ ρ (hR ρ)⟩

end Twist

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] {b₀ : B}

/-! ### Convergence of connections and of their horizontal lifts -/

section Convergence

/-- The map `a ↦ s a · u a` from the universal cover to the total space is horizontal for `A`, for a
smooth function `u` to the group. -/
private structure IsHorizontalTwist (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (s : UniversalCover b₀ → ManifoldTotalSpace G P) (u : UniversalCover b₀ → G) : Prop where
  contMDiff : ContMDiff IB IG ∞ u
  mfderiv_mem (a : UniversalCover b₀) (v : TangentSpace IB a) :
    mfderiv IB (IB.prod IG) (fun a ↦ op (u a) • s a) a v ∈
      horizontalDistribution A (op (u a) • s a)

/-- **The local form of a connection with a twisted horizontal lift.** If `s` is a lift and `u` a
function to the group such that `a ↦ s a · u a` is horizontal for `A`, then near every point `A` is
the pullback `h_u^* θ` for `h_u y = u(ψ (π y))⁻¹ h y`, where `y = s (ψ (π y)) · h y`. -/
private theorem IsHorizontalTwist.apply_eq_mpullback
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {s : UniversalCover b₀ → ManifoldTotalSpace G P} {u : UniversalCover b₀ → G}
    (hu : IsHorizontalTwist A s u) (hA : IsConnectionForm A) (hs : ContMDiff IB (IB.prod IG) ∞ s)
    {ψ : B → UniversalCover b₀} {h : ManifoldTotalSpace G P → G} {x : ManifoldTotalSpace G P}
    (hh : ContMDiffAt (IB.prod IG) IG ∞ h x)
    (hψ : ContMDiffAt IB IB ∞ ψ (ManifoldTotalSpace.proj G P x))
    (hx : ∀ᶠ y in 𝓝 x, op (h y) • s (ψ (ManifoldTotalSpace.proj G P y)) = y) :
    A.val x = mpullback (IB.prod IG) IG
      (fun y ↦ (u (ψ (ManifoldTotalSpace.proj G P y)))⁻¹ * h y)
      (leftMaurerCartanForm IG G).val x := by
  have hψ' : ContMDiffAt (IB.prod IG) IB ∞ (fun y ↦ ψ (ManifoldTotalSpace.proj G P y)) x :=
    hψ.comp x (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x)
  have hus : ContMDiff IB (IB.prod IG) ∞ fun a ↦ op (u a) • s a :=
    (contMDiff_op_smul (n := ∞)).comp (hs.prodMk hu.contMDiff)
  refine hA.apply_eq_mpullback_leftMaurerCartanForm
    (t := (fun a ↦ op (u a) • s a) ∘ fun y ↦ ψ (ManifoldTotalSpace.proj G P y))
    (((hus _).comp x hψ').mdifferentiableAt (by simp))
    ((((hu.contMDiff _).comp x hψ').inv.mul hh).mdifferentiableAt (by simp)) ?_ fun v ↦ ?_
  · filter_upwards [hx] with y hy
    rw [comp_apply, smul_smul, ← op_mul, mul_inv_cancel_left, hy]
  · rw [mfderiv_comp_apply x ((hus _).mdifferentiableAt (by simp))
      (hψ'.mdifferentiableAt (by simp))]
    exact hu.mfderiv_mem _ _

variable {C EC HC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
  {F : C → UniversalCover b₀ → G} {c₀ : C}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- For a family of maps `F c` which is jointly smooth near `{c₀} × X`, the forms `h_c^* θ` for
`h_c y = F_c(ψ (π y))⁻¹ h y` are jointly smooth in `c` and the point. -/
private theorem eventually_contMDiffAt_mpullback_leftMaurerCartanForm
    {ψ : B → UniversalCover b₀} {h : ManifoldTotalSpace G P → G} {x₁ : ManifoldTotalSpace G P}
    (hF : ∀ e, ∀ᶠ q in 𝓝 (c₀, e), ContMDiffAt (IC.prod IB) IG ∞ (uncurry F) q)
    (hh : ∀ᶠ x in 𝓝 x₁, ContMDiffAt (IB.prod IG) IG ∞ h x)
    (hψ : ∀ᶠ x in 𝓝 x₁, ContMDiffAt IB IB ∞ ψ (ManifoldTotalSpace.proj G P x)) :
    ∀ᶠ z in 𝓝 (c₀, x₁), ContMDiffAt (IC.prod (IB.prod IG))
      ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun z : C × ManifoldTotalSpace G P ↦ TotalSpace.mk' ((EB × EG) [⋀^Fin 1]→L[ℝ] EG)
        (E := fun y : ManifoldTotalSpace G P ↦
          TangentSpace (IB.prod IG) y [⋀^Fin 1]→L[ℝ] Trivial (ManifoldTotalSpace G P) EG y) z.2
        (mpullback (IB.prod IG) IG
          (fun y ↦ (F z.1 (ψ (ManifoldTotalSpace.proj G P y)))⁻¹ * h y)
          (leftMaurerCartanForm IG G).val z.2)) z := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  have hlim : Tendsto (fun z : C × ManifoldTotalSpace G P ↦
      (z.1, ψ (ManifoldTotalSpace.proj G P z.2))) (𝓝 (c₀, x₁))
      (𝓝 (c₀, ψ (ManifoldTotalSpace.proj G P x₁))) :=
    (continuousAt_fst (p := (c₀, x₁))).tendsto.prodMk_nhds
      ((hψ.self_of_nhds.continuousAt.tendsto.comp (hπ.continuous.tendsto x₁)).comp
        (continuousAt_snd (p := (c₀, x₁))).tendsto)
  filter_upwards [hlim.eventually (hF _), continuousAt_snd.eventually hh,
    continuousAt_snd.eventually hψ] with z hz hhz hψz
  refine ContMDiffAt.mpullback_form_family (n := ∞) (J := IC.prod (IB.prod IG))
    (f := fun (z : C × ManifoldTotalSpace G P) y ↦
      (F z.1 (ψ (ManifoldTotalSpace.proj G P y)))⁻¹ * h y) (g := Prod.snd) (p₀ := z)
    ((leftMaurerCartanForm IG G).contMDiff _) ?_ contMDiffAt_snd (by simp)
  have h₂ : ContMDiffAt ((IC.prod (IB.prod IG)).prod (IB.prod IG)) (IB.prod IG) ∞
      (Prod.snd : (C × ManifoldTotalSpace G P) × ManifoldTotalSpace G P → _) (z, z.2) :=
    contMDiffAt_snd
  have h₃ : ContMDiffAt (IB.prod IG) IB ∞ (fun y ↦ ψ (ManifoldTotalSpace.proj G P y)) z.2 :=
    hψz.comp z.2 (hπ z.2)
  have h₁ : ContMDiffAt ((IC.prod (IB.prod IG)).prod (IB.prod IG)) (IC.prod IB) ∞
      (fun q : (C × ManifoldTotalSpace G P) × ManifoldTotalSpace G P ↦
        (q.1.1, ψ (ManifoldTotalSpace.proj G P q.2))) (z, z.2) :=
    (contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk (h₃.comp (z, z.2) (f := Prod.snd) h₂)
  exact (hz.comp (z, z.2) h₁).inv.mul (hhz.comp (z, z.2) (f := Prod.snd) h₂)

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} [PathConnectedSpace B]

/-- **Convergence of flat connections from convergence of their horizontal lifts.** Let `F` be a
family of maps `X → G` on the universal cover which is jointly smooth near `{c₀} × X`, and `s` a
smooth lift of the covering projection. If the flat connections `A₀` and `Φ y` have the horizontal
lifts `s · F c₀` and `s · F (c y)`, and `c y` tends to `c₀`, then `Φ y` tends to `A₀` in the weak
Whitney topology. -/
private theorem tendsto_flatConnectionForms_of_twist
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {Y : Type*} {l : Filter Y}
    {c : Y → C} (hc : Tendsto c l (𝓝 c₀)) {A₀ : flatConnectionForms G P IB IG hβ}
    {Φ : Y → flatConnectionForms G P IB IG hβ} {s : UniversalCover b₀ → ManifoldTotalSpace G P}
    (hs : ContMDiff IB (IB.prod IG) ∞ s) (hsp : ∀ a, ManifoldTotalSpace.proj G P (s a) = a.proj)
    (hF : ∀ a, ∀ᶠ q in 𝓝 (c₀, a), ContMDiffAt (IC.prod IB) IG ∞ (uncurry F) q)
    (h₀ : IsHorizontalTwist
      (A₀ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) s (F c₀))
    (hΦ : ∀ᶠ y in l, IsHorizontalTwist
      (Φ y : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) s (F (c y))) :
    Tendsto Φ l (𝓝 A₀) := by
  have := FiniteDimensional.proper_real (EB × EG)
  refine tendsto_subtype_rng.2 <|
    SmoothForm.tendsto_weakWhitney_of_eventually_contMDiffAt (I' := IC) hc fun x₁ ↦ ?_
  obtain ⟨ψ, h, hev⟩ := exists_localInverse_op_smul_eq (IG := IG)
    (UniversalCover.proj_surjective (x₀ := b₀)) (UniversalCover.isLocalDiffeomorph_proj b₀)
    hs hsp x₁
  -- Near `x₁`, the connection with horizontal lift `s · F z` is the pullback of the Maurer–Cartan
  -- form by `y ↦ F_z(ψ (π y))⁻¹ h y`.
  refine ⟨fun z x ↦ mpullback (IB.prod IG) IG
      (fun y ↦ (F z (ψ (ManifoldTotalSpace.proj G P y)))⁻¹ * h y) (leftMaurerCartanForm IG G).val x,
    eventually_contMDiffAt_mpullback_leftMaurerCartanForm hF (hev.mono fun _ h ↦ h.1)
      (hev.mono fun _ h ↦ h.2.1), _, eventually_eventually_nhds.2 hev, fun x hx ↦ ?_, ?_⟩
  · exact h₀.apply_eq_mpullback ((mem_flatConnectionForms_iff hβ).1 A₀.property).1 hs
        hx.self_of_nhds.1 hx.self_of_nhds.2.1 (hx.mono fun _ h ↦ h.2.2.2)
  · filter_upwards [hΦ] with y hy x hx
    exact hy.apply_eq_mpullback ((mem_flatConnectionForms_iff hβ).1 (Φ y).property).1 hs
        hx.self_of_nhds.1 hx.self_of_nhds.2.1 (hx.mono fun _ h ↦ h.2.2.2)

end Convergence

/-! ### The holonomy is an open map -/

variable [PathConnectedSpace B] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀)

/-- **Local sections of the holonomy, continuous at a point.** Over a compact base, let `A₀` be a
flat connection with holonomy `ρ₀` at `y₀`. To every representation `ρ` near `ρ₀` one can assign a
flat connection `Φ ρ` with holonomy `ρ` at `y₀`, such that `Φ ρ` tends to `A₀` in the weak Whitney
topology as `ρ` tends to `ρ₀`. -/
theorem exists_tendsto_flatHolonomy_eq (A₀ : flatConnectionForms G P IB IG hβ) :
    ∃ Φ : (FundamentalGroup B b₀ →* G) → flatConnectionForms G P IB IG hβ,
      Tendsto Φ (𝓝 (flatHolonomy hβ y₀ hy₀ A₀)) (𝓝 A₀) ∧
      ∀ᶠ ρ in 𝓝 (flatHolonomy hβ y₀ hy₀ A₀), flatHolonomy hβ y₀ hy₀ (Φ ρ) = ρ := by
  set ρ₀ := flatHolonomy hβ y₀ hy₀ A₀ with hρ₀
  obtain ⟨S, F, hF, hF₀, hFρ, hsm⟩ := exists_twist (IB := IB) (IG := IG) ρ₀
  -- The horizontal lift `s` of the universal cover for `A₀`.
  have hA₀ := (mem_flatConnectionForms_iff hβ).1 A₀.property
  have hq := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA₀.1 hA₀.2
  set s := WithHorizontalLeafTopology.universalCoverLift hq y₀ hy₀
  have hs : ContMDiff IB (IB.prod IG) ∞ s :=
    WithHorizontalLeafTopology.contMDiff_universalCoverLift hA₀.1 hA₀.2 hq y₀ hy₀
  have hsp (a) : ManifoldTotalSpace.proj G P (s a) = a.proj :=
    WithHorizontalLeafTopology.proj_universalCoverLift hq y₀ hy₀ a
  have hs₀ : s (basepointLift b₀) = y₀ :=
    WithHorizontalLeafTopology.universalCoverLift_basepointLift hq y₀ hy₀
  have hsρ (γ a) : s (γ • a) = op (ρ₀ γ)⁻¹ • s a := by
    rw [hρ₀, flatHolonomy_eq_holonomy hβ hy₀ A₀ hq]
    exact WithHorizontalLeafTopology.universalCoverLift_smul hq y₀ hy₀ hA₀.1 γ a
  -- For `ρ` near `ρ₀`, the twist `s · F_ρ` has the equivariance of `ρ`, so it is horizontal for a
  -- flat connection with holonomy `ρ`.
  have hex : ∀ᶠ ρ in 𝓝 ρ₀, ∃ A : flatConnectionForms G P IB IG hβ, flatHolonomy hβ y₀ hy₀ A = ρ ∧
      IsHorizontalTwist (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) s
        (F fun i : S ↦ ρ i) := by
    refine hsm.mono fun ρ hρ ↦ ?_
    obtain ⟨A, hA, hor⟩ := exists_flatHolonomy_eq hβ (ρ := ρ)
      (s := fun a ↦ op (F (fun i : S ↦ ρ i) a) • s a)
      ((contMDiff_op_smul (n := ∞)).comp (hs.prodMk hρ))
      (fun a ↦ by rw [ManifoldTotalSpace.proj_smul, hsp]) (fun γ a ↦ by
        rw [(hFρ ρ).2, hsρ, smul_smul, smul_smul, ← op_mul, ← op_mul]
        congr 2
        group)
      (by rw [(hFρ ρ).1, op_one, one_smul, hs₀]) hy₀
    exact ⟨A, hA, hρ, hor⟩
  obtain ⟨Φ, hΦ⟩ := hex.choice
  refine ⟨Φ, tendsto_flatConnectionForms_of_twist hβ
    ((continuous_pi fun i ↦ PointwiseTopology.continuous_eval _).tendsto ρ₀) hs hsp hF
    ⟨contMDiff_const.congr hF₀, fun a v ↦ ?_⟩ (hΦ.mono fun ρ hρ ↦ hρ.2), hΦ.mono fun ρ hρ ↦ hρ.1⟩
  have hF₀s : (fun a ↦ op (F (fun i : S ↦ ρ₀ i) a) • s a) = s :=
    funext fun a ↦ by rw [hF₀, op_one, one_smul]
  rw [hF₀s, congrFun hF₀s a]
  exact WithHorizontalLeafTopology.mfderiv_universalCoverLift_mem hA₀.1 hA₀.2 hq y₀ hy₀ a v

/-- **The holonomy representation is an open function of the flat connection** over a compact base,
for the weak Whitney topology on flat connection forms and pointwise convergence of representations.
-/
theorem isOpenMap_flatHolonomy :
    IsOpenMap (flatHolonomy hβ y₀ hy₀ : flatConnectionForms G P IB IG hβ → _) := by
  refine IsOpenMap.of_nhds_le fun A ↦ ?_
  obtain ⟨Φ, hΦ, hΦh⟩ := exists_tendsto_flatHolonomy_eq hβ hy₀ A
  calc 𝓝 (flatHolonomy hβ y₀ hy₀ A)
      = map (fun ρ ↦ flatHolonomy hβ y₀ hy₀ (Φ ρ)) (𝓝 (flatHolonomy hβ y₀ hy₀ A)) :=
        (map_congr hΦh).trans map_id |>.symm
    _ ≤ map (flatHolonomy hβ y₀ hy₀) (𝓝 A) := by
        exact map_map.symm.trans_le (map_mono hΦ)

/-- **The holonomy map of the framed moduli space is an open embedding** into the space of
representations of the fundamental group, over a compact base and for the weak Whitney topology. -/
theorem isOpenEmbedding_framedFlatModuliHolonomy :
    IsOpenEmbedding (framedFlatModuliHolonomy IB IG hβ y₀ hy₀) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_framedFlatModuliHolonomy_weakWhitney hβ hy₀)
    (framedFlatModuliHolonomy_injective hβ hy₀) (.of_comp continuous_quotient_mk'
      Quotient.mk''_surjective ?_)
  convert isOpenMap_flatHolonomy hβ hy₀ using 1
  exact funext fun A ↦ framedFlatModuliHolonomy_mk hβ hy₀ A

/-- **The holonomy map of the moduli space is an open embedding** into the quotient by conjugation
of the space of representations of the fundamental group, over a compact base and for the weak
Whitney topology. -/
theorem isOpenEmbedding_flatModuliHolonomy :
    IsOpenEmbedding (flatModuliHolonomy IB IG hβ y₀ hy₀) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_flatModuliHolonomy_weakWhitney hβ hy₀)
    (flatModuliHolonomy_injective hβ hy₀) (.of_comp continuous_quotient_mk'
      Quotient.mk''_surjective ?_)
  have : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
  convert (isOpenMap_quotient_mk'_mul (Γ := ConjAct G)).comp
    (isOpenMap_flatHolonomy hβ hy₀) using 1
  exact funext fun A ↦
    (flatModuliHolonomy_mk hβ hy₀ A).trans (MonoidHom.quotient_mk_eq_conjugacyClass _).symm

variable [ContinuousMul G]

variable (IB IG y₀) in
/-- **The framed moduli space of flat connections is homeomorphic to the framed representation
locus**, over a compact base and for the weak Whitney topology on flat connection forms: the
holonomy map at `y₀`, `TauCeti.PrincipalBundle.framedFlatModuliHolonomyEquiv`, as a homeomorphism.
-/
def framedFlatModuliHolonomyHomeomorph :
    framedFlatModuli IB IG hβ y₀ ≃ₜ framedRepresentationLocus IB IG b₀ y₀ :=
  (framedFlatModuliHolonomyEquiv IB IG hβ y₀ hy₀).toHomeomorphOfIsInducing <|
    (IsInducing.of_comp_iff .subtypeVal).1 <| by
      simpa only [comp_def, coe_framedFlatModuliHolonomyEquiv_apply] using
        (isOpenEmbedding_framedFlatModuliHolonomy hβ hy₀).isInducing

/-- The underlying equivalence of `framedFlatModuliHolonomyHomeomorph` is
`framedFlatModuliHolonomyEquiv`. -/
@[simp]
theorem framedFlatModuliHolonomyHomeomorph_toEquiv :
    (framedFlatModuliHolonomyHomeomorph IB IG hβ y₀ hy₀).toEquiv =
      framedFlatModuliHolonomyEquiv IB IG hβ y₀ hy₀ :=
  (rfl)

/-- The homeomorphism onto the framed representation locus is the holonomy map. -/
@[simp]
theorem coe_framedFlatModuliHolonomyHomeomorph_apply (c : framedFlatModuli IB IG hβ y₀) :
    (framedFlatModuliHolonomyHomeomorph IB IG hβ y₀ hy₀ c :
      FundamentalGroup B b₀ →* G) = framedFlatModuliHolonomy IB IG hβ y₀ hy₀ c :=
  coe_framedFlatModuliHolonomyEquiv_apply hβ hy₀ c

/-- The inverse homeomorphism sends `ρ` to the class of framed flat connections with holonomy
`ρ`. -/
@[simp]
theorem framedFlatModuliHolonomy_framedFlatModuliHolonomyHomeomorph_symm
    (ρ : framedRepresentationLocus IB IG b₀ y₀) :
    framedFlatModuliHolonomy IB IG hβ y₀ hy₀
      ((framedFlatModuliHolonomyHomeomorph IB IG hβ y₀ hy₀).symm ρ) = ρ :=
  framedFlatModuliHolonomy_framedFlatModuliHolonomyEquiv_symm hβ hy₀ ρ

variable (IB IG y₀) in
/-- **The moduli space of flat connections is homeomorphic to the representation locus**, over a
compact base and for the weak Whitney topology on flat connection forms: the holonomy map,
`TauCeti.PrincipalBundle.flatModuliHolonomyEquiv`, as a homeomorphism. All flat connections are
included, also the reducible ones. -/
def flatModuliHolonomyHomeomorph :
    flatModuli G P IB IG hβ ≃ₜ representationLocus G P IB IG b₀ :=
  (flatModuliHolonomyEquiv IB IG hβ y₀ hy₀).toHomeomorphOfIsInducing <|
    (IsInducing.of_comp_iff .subtypeVal).1 <| by
      simpa only [comp_def, coe_flatModuliHolonomyEquiv_apply] using
        (isOpenEmbedding_flatModuliHolonomy hβ hy₀).isInducing

/-- The underlying equivalence of `flatModuliHolonomyHomeomorph` is `flatModuliHolonomyEquiv`. -/
@[simp]
theorem flatModuliHolonomyHomeomorph_toEquiv :
    (flatModuliHolonomyHomeomorph IB IG hβ y₀ hy₀).toEquiv =
      flatModuliHolonomyEquiv IB IG hβ y₀ hy₀ :=
  (rfl)

/-- The homeomorphism onto the representation locus is the holonomy map. -/
@[simp]
theorem coe_flatModuliHolonomyHomeomorph_apply (c : flatModuli G P IB IG hβ) :
    (flatModuliHolonomyHomeomorph IB IG hβ y₀ hy₀ c :
      MonoidHom.ConjugacyClass (FundamentalGroup B b₀) G) =
        flatModuliHolonomy IB IG hβ y₀ hy₀ c :=
  coe_flatModuliHolonomyEquiv_apply hβ hy₀ c

/-- The inverse homeomorphism sends `c` to the class of flat connections with holonomy `c`. -/
@[simp]
theorem flatModuliHolonomy_flatModuliHolonomyHomeomorph_symm
    (c : representationLocus G P IB IG b₀) :
    flatModuliHolonomy IB IG hβ y₀ hy₀
      ((flatModuliHolonomyHomeomorph IB IG hβ y₀ hy₀).symm c) = c :=
  flatModuliHolonomy_flatModuliHolonomyEquiv_symm hβ hy₀ c

/-! ### The representation loci are open -/

/-- **The framed representation locus is open** in the space of representations, over a compact
base: if `P` has an isomorphism with the flat bundle of `ρ₀` sending `y₀` to `[e₀, 1]`, so does the
flat bundle of every representation near `ρ₀`. -/
theorem isOpen_framedRepresentationLocus {y₀ : ManifoldTotalSpace G P}
    (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀) :
    IsOpen (framedRepresentationLocus IB IG b₀ y₀) := by
  have : LieGroup IG (minSmoothness ℝ 3) G := .of_le (n := ∞) (by simp)
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  rw [← range_framedFlatModuliHolonomy hβ hy₀]
  exact (isOpenEmbedding_framedFlatModuliHolonomy hβ hy₀).isOpen_range

/-- **The representation locus is open** in the space of conjugacy classes of representations, over
a compact base. -/
theorem isOpen_representationLocus : IsOpen (representationLocus G P IB IG b₀) := by
  obtain ⟨y₀, hy₀⟩ := ManifoldTotalSpace.proj_surjective (F := G) (E := P) b₀
  rw [← image_conjugacyClass_framedRepresentationLocus hy₀,
    ← funext MonoidHom.quotient_mk_eq_conjugacyClass]
  exact isOpenMap_quotient_mk'_mul (Γ := ConjAct G) _ (isOpen_framedRepresentationLocus hy₀)

/-! ### Deforming the representation does not change the flat bundle -/

section Deform

section Iso

variable {E H X K M₁ M₂ M₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M₃]
  [ChartedSpace H M₁] [ChartedSpace H M₂] [ChartedSpace H M₃] [SMul Kᵐᵒᵖ M₁] [SMul Kᵐᵒᵖ M₂]
  [SMul Kᵐᵒᵖ M₃] {p₁ : M₁ → X} {p₂ : M₂ → X} {p₃ : M₃ → X}

/-- The inverse of a diffeomorphism over the identity of `X` commuting with the right actions of
`K` is again one. -/
private theorem diffeomorph_symm_aux {Φ : M₁ ≃ₘ⟮I, I⟯ M₂}
    (hΦ : ∀ y, p₂ (Φ y) = p₁ y) (hΦg : ∀ (h : K) y, Φ (op h • y) = op h • Φ y) :
    (∀ y, p₁ (Φ.symm y) = p₂ y) ∧ ∀ (h : K) y, Φ.symm (op h • y) = op h • Φ.symm y :=
  ⟨fun y ↦ by rw [← hΦ, Φ.apply_symm_apply], fun h y ↦ Φ.symm_apply_eq.2
    ((hΦg h _).trans (congrArg _ (Φ.apply_symm_apply y))).symm⟩

/-- The composite of two diffeomorphisms over the identity of `X` commuting with the right actions
of `K` is again one. -/
private theorem diffeomorph_trans_aux {Φ : M₁ ≃ₘ⟮I, I⟯ M₂} {Ψ : M₂ ≃ₘ⟮I, I⟯ M₃}
    (hΦ : ∀ y, p₂ (Φ y) = p₁ y) (hΦg : ∀ (h : K) y, Φ (op h • y) = op h • Φ y)
    (hΨ : ∀ y, p₃ (Ψ y) = p₂ y) (hΨg : ∀ (h : K) y, Ψ (op h • y) = op h • Ψ y) :
    (∀ y, p₃ (Φ.trans Ψ y) = p₁ y) ∧ ∀ (h : K) y, Φ.trans Ψ (op h • y) = op h • Φ.trans Ψ y :=
  ⟨fun y ↦ by rw [Diffeomorph.coe_trans, comp_apply, hΨ, hΦ],
    fun h y ↦ by rw [Diffeomorph.coe_trans, comp_apply, comp_apply, hΦg, hΨg]⟩

end Iso

variable (IB IG) in
/-- The flat bundles of `ρ` and `σ` are isomorphic: there is a diffeomorphism between their total
spaces over the identity of `B` and commuting with the right actions. -/
private def FlatBundleIso (ρ σ : FundamentalGroup B b₀ →* G) : Prop :=
  ∃ Φ : ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber
      ≃ₘ⟮IB.prod IG, IB.prod IG⟯
        ManifoldTotalSpace G (σ.flatBundleCore isQuotientCoveringMap).Fiber,
    (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G _ y) ∧
    ∀ (h : G) y, Φ (op h • y) = op h • Φ y

/-- **Representations in a preconnected set have isomorphic flat bundles**, over a compact base: for
`ρ` and `σ` in a preconnected set of homomorphisms `π₁(B, b₀) →* G`, for the topology of pointwise
convergence, there is a diffeomorphism between the total spaces of their flat bundles over the
identity of `B` and commuting with the right actions. By
`TauCeti.PrincipalBundle.isOpen_representationLocus`, the isomorphism class of the flat bundle is a
locally constant function of the representation. -/
theorem _root_.IsPreconnected.exists_diffeomorph_flatBundleCore
    {s : Set (FundamentalGroup B b₀ →* G)} (hs : IsPreconnected s)
    {ρ σ : FundamentalGroup B b₀ →* G} (hρ : ρ ∈ s) (hσ : σ ∈ s) :
    ∃ Φ : ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber
        ≃ₘ⟮IB.prod IG, IB.prod IG⟯
          ManifoldTotalSpace G (σ.flatBundleCore isQuotientCoveringMap).Fiber,
      (∀ y, ManifoldTotalSpace.proj G _ (Φ y) = ManifoldTotalSpace.proj G _ y) ∧
      ∀ (h : G) y, Φ (op h • y) = op h • Φ y := by
  refine hs.induction₂ (FlatBundleIso IB IG) (fun ρ _ ↦ ?_)
    (fun _ _ _ _ _ _ ⟨Φ, hΦ, hΦg⟩ ⟨Ψ, hΨ, hΨg⟩ ↦ ⟨Φ.trans Ψ, diffeomorph_trans_aux hΦ hΦg hΨ hΨg⟩)
    (fun _ _ _ _ ⟨Φ, hΦ, hΦg⟩ ↦ ⟨Φ.symm, diffeomorph_symm_aux hΦ hΦg⟩) hρ hσ
  -- The representations with flat bundle isomorphic to that of `ρ` form a neighbourhood of `ρ`.
  simp_rw [FlatBundleIso, ← MonoidHom.conjugacyClass_mem_representationLocus_iff]
  refine nhdsWithin_le_nhds (PointwiseTopology.continuous_conjugacyClass.continuousAt
    (isOpen_representationLocus.mem_nhds ?_))
  exact (ρ.conjugacyClass_mem_representationLocus_iff).2
    ⟨Diffeomorph.refl _ _ _, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

omit [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- **The representation locus contains every preconnected set of representations that it meets**:
over a compact base, if one representation in a preconnected set has a flat bundle isomorphic to
`P`, all of them do. -/
theorem _root_.IsPreconnected.conjugacyClass_mem_representationLocus
    {s : Set (FundamentalGroup B b₀ →* G)} (hs : IsPreconnected s)
    {ρ σ : FundamentalGroup B b₀ →* G} (hρ : ρ ∈ s) (hσ : σ ∈ s)
    (h : ρ.conjugacyClass ∈ representationLocus G P IB IG b₀) :
    σ.conjugacyClass ∈ representationLocus G P IB IG b₀ := by
  rw [MonoidHom.conjugacyClass_mem_representationLocus_iff] at h ⊢
  obtain ⟨Φ, hΦ, hΦg⟩ := h
  obtain ⟨Ψ, hΨ, hΨg⟩ := hs.exists_diffeomorph_flatBundleCore (IB := IB) (IG := IG) hρ hσ
  exact ⟨Φ.trans Ψ, diffeomorph_trans_aux hΦ hΦg hΨ hΨg⟩

end Deform

end TauCeti.PrincipalBundle
