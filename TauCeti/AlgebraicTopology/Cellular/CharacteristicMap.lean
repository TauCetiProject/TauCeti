/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SkeletonNeighborhood
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Excision
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Push
public import TauCeti.Topology.CWComplex.Classical.OpenCells

/-!
# The characteristic maps of the `n`-cells induce isomorphisms on relative homology and cohomology

For a relative CW complex, the characteristic maps of the `n`-cells assemble into a map of pairs
`TauCeti.characteristicPairMap C n : ∐ⱼ (Dⁿ, Sⁿ⁻¹) ⟶ (Xⁿ, Xⁿ⁻¹)` from the disjoint union, over
the `n`-cells `j`, of copies of the closed unit ball of `Fin n → ℝ` relative to their boundary
spheres (`TauCeti.sigmaDiskPair`) to the skeletal pair.  This map induces isomorphisms on relative
singular homology in every degree; in degree `n` it identifies the cellular chain group
`Hₙ(Xⁿ, Xⁿ⁻¹)` with the relative homology of the disjoint union of the disk pairs, through maps
of pairs rather than abstract isomorphisms.

The proof compares both pairs with their versions in which the subspace has been thickened to an
open set.  On the side of the complex,
`TauCeti.isIso_singularHomologyMap_skeletonPairToOpenNeighborhood` replaces `Xⁿ⁻¹` by its open
neighbourhood `TauCeti.skeletonOpenNeighborhood C n`, obtained by removing the closed inner half of
every open `n`-cell.  On the side of the disks, the radial deformation `TauCeti.radialPush 2⁻¹`
replaces the boundary spheres by the open shells `2⁻¹ < ‖y‖ ≤ 1`.  The characteristic maps carry
the thickened disk pairs to the thickened skeletal pair, and both thickened pairs contain the
disjoint union of the open balls relative to their open shells: in the disks this is excision of
the boundary spheres, and in the complex, where the open balls map homeomorphically onto the open
`n`-cells (`TauCeti.iUnionOpenCellHomeomorph`), it is excision of `Xⁿ⁻¹`.  In both cases the
inclusion of the open balls is an open embedding and the thickened subspace is open, which is the
form of excision available for all three theories below.

The same argument applies to relative homology with local coefficients: the thickenings are
homotopy equivalences of pairs and excision holds with local coefficients, so for every local
coefficient system `L` on `Xⁿ` the characteristic maps induce isomorphisms
`Hₖ(∐ⱼ (Dⁿ, Sⁿ⁻¹); χ*L) ≅ Hₖ(Xⁿ, Xⁿ⁻¹; L)`
(`TauCeti.isIso_twistedHomologyMap_characteristicPairMap`).

So do they on relative cohomology with values in a local system,
`Hᵏ(Xⁿ, Xⁿ⁻¹; L) ≅ Hᵏ(∐ⱼ (Dⁿ, Sⁿ⁻¹); χ*L)`
(`TauCeti.isIso_directCohomologyMap_characteristicPairMap`), with excision in the form
`TopPair.isIso_directCohomologyMap_of_isOpenEmbedding`.

## Main definitions and results

* `TauCeti.sigmaDiskPair ι n`: the pair `∐ᵢ (Dⁿ, Sⁿ⁻¹)`.
* `TauCeti.sigmaRadialHomotopy ι n`: the radial deformation of `∐ᵢ Dⁿ`, which fixes the boundary
  spheres and pushes the shells `2⁻¹ ≤ ‖y‖ ≤ 1` onto them.
* `TauCeti.sigmaCellMap C n`: the characteristic maps of the `n`-cells, as one map `∐ⱼ Dⁿ ⟶ X`.
* `TauCeti.characteristicPairMap C n`: the characteristic maps of the `n`-cells, as a map of pairs
  `∐ⱼ (Dⁿ, Sⁿ⁻¹) ⟶ (Xⁿ, Xⁿ⁻¹)`.
* `TauCeti.isIso_singularHomologyMap_characteristicPairMap`: it induces isomorphisms on relative
  singular homology in every degree.
* `TauCeti.cellularChainGroupIsoSigmaDiskPair`: the resulting isomorphism from the cellular chain
  group `Hₙ(Xⁿ, Xⁿ⁻¹)` to the relative homology of `∐ⱼ (Dⁿ, Sⁿ⁻¹)`.
* `TauCeti.isIso_twistedHomologyMap_characteristicPairMap`: the characteristic maps induce
  isomorphisms on relative homology with local coefficients in every degree.
* `TauCeti.quasiIso_directCochainComplexMap_characteristicPairMap`,
  `TauCeti.isIso_directCohomologyMap_characteristicPairMap`: they induce a quasi-isomorphism of
  relative cochains, and isomorphisms on relative cohomology, with values in a local system.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Lemma 2.34 and its proof, and Proposition 2.22 for the comparison through good
  pairs; Section 3.H for homology and cohomology with local coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex unitInterval

universe w v u

namespace TauCeti

section DiskPair

variable (ι : Type w) (n : ℕ)

/-- The pair `∐ᵢ (Dⁿ, Sⁿ⁻¹)`: the disjoint union, over `i : ι`, of copies of the closed unit
ball of `Fin n → ℝ`, relative to the disjoint union of their boundary spheres.  The closed unit
ball is the domain of the characteristic maps of the `n`-cells of a CW complex. -/
abbrev sigmaDiskPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
    {p | ‖(p.2 : Fin n → ℝ)‖ = 1}

/-- The disks of `TauCeti.sigmaDiskPair` relative to the open shells `2⁻¹ < ‖y‖ ≤ 1`. -/
private abbrev sigmaShellPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖}

/-- The open balls inside the disks of `TauCeti.sigmaDiskPair`, relative to the open shells
`2⁻¹ < ‖y‖ < 1`. -/
private abbrev sigmaOpenShellPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, ball (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖}

private lemma continuous_norm_sigma_snd :
    Continuous fun p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 ↦ ‖(p.2 : Fin n → ℝ)‖ :=
  continuous_sigma fun _ ↦ continuous_norm.comp continuous_subtypeVal

private lemma radialPush_mem_closedBall (t : I) (y : closedBall (0 : Fin n → ℝ) 1) :
    radialPush 2⁻¹ t (y : Fin n → ℝ) ∈ closedBall (0 : Fin n → ℝ) 1 :=
  mem_closedBall_zero_iff.2 <|
    norm_radialPush_le_one t (mem_closedBall_zero_iff.1 y.property)

/-- The radial deformation `TauCeti.radialPush 2⁻¹`, applied in every disk of `∐ᵢ Dⁿ`. -/
def sigmaRadialPush :
    C(I × (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1), Σ _ : ι, closedBall (0 : Fin n → ℝ) 1) where
  toFun q := ⟨q.2.1, radialPush 2⁻¹ q.1 q.2.2, radialPush_mem_closedBall n q.1 q.2.2⟩
  continuous_toFun := by
    -- Move the time coordinate into the summands, where the deformation is continuous.
    refine (continuous_sigma_map (f₁ := id) (τ := fun _ : ι ↦ closedBall (0 : Fin n → ℝ) 1)
      (f₂ := fun _ (q : closedBall (0 : Fin n → ℝ) 1 × I) ↦
      (⟨radialPush 2⁻¹ q.2 q.1, radialPush_mem_closedBall n q.2 q.1⟩ :
        closedBall (0 : Fin n → ℝ) 1)) |>.2 fun _ ↦ ?_).comp
      ((Homeomorph.sigmaProdDistrib (ι := ι) (X := fun _ ↦ closedBall (0 : Fin n → ℝ) 1)
        (Y := I)).continuous.comp continuous_swap)
    exact Continuous.subtype_mk ((continuous_radialPush (by norm_num)).comp
      (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))) _

/-- The radial deformation of the disks, from the identity to the map pushing the shells onto the
boundary spheres. -/
def sigmaRadialHomotopy :
    (ContinuousMap.id _).Homotopy ((sigmaRadialPush ι n).curry 1) where
  toContinuousMap := sigmaRadialPush ι n
  map_zero_left _ := Sigma.ext rfl (heq_of_eq (Subtype.ext (radialPush_zero _ _)))
  map_one_left _ := rfl

/-- In every disk, `TauCeti.sigmaRadialHomotopy` is the radial deformation
`TauCeti.radialPush 2⁻¹`. -/
lemma coe_sigmaRadialHomotopy_apply (t : I) (p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1) :
    ((sigmaRadialHomotopy ι n (t, p)).2 : Fin n → ℝ) = radialPush 2⁻¹ t (p.2 : Fin n → ℝ) :=
  (rfl)

/-- `TauCeti.sigmaRadialHomotopy` keeps every point in its disk. -/
@[simp]
lemma sigmaRadialHomotopy_apply_fst (t : I) (p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1) :
    (sigmaRadialHomotopy ι n (t, p)).1 = p.1 :=
  (rfl)

/-- `TauCeti.sigmaRadialHomotopy` fixes the boundary spheres of the disks. -/
lemma sigmaRadialHomotopy_apply_of_norm_eq_one (t : I) {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1}
    (hp : ‖(p.2 : Fin n → ℝ)‖ = 1) : sigmaRadialHomotopy ι n (t, p) = p :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext
    (radialPush_of_norm_eq_one (by norm_num) (by norm_num) _ hp)))

/-- `TauCeti.sigmaRadialHomotopy` does not decrease the norm of the disk coordinate. -/
lemma norm_le_norm_sigmaRadialHomotopy (t : I) (p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1) :
    ‖(p.2 : Fin n → ℝ)‖ ≤ ‖((sigmaRadialHomotopy ι n (t, p)).2 : Fin n → ℝ)‖ :=
  norm_le_norm_radialPush (by norm_num) (by norm_num) _ (mem_closedBall_zero_iff.1 p.2.property)

/-- At time `1`, `TauCeti.sigmaRadialHomotopy` pushes the shells `2⁻¹ ≤ ‖y‖ ≤ 1` onto the
boundary spheres. -/
lemma norm_sigmaRadialHomotopy_one {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1}
    (hp : 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖) : ‖((sigmaRadialHomotopy ι n (1, p)).2 : Fin n → ℝ)‖ = 1 :=
  norm_radialPush_one (by norm_num) hp

/-- The boundary spheres of the disks of `∐ᵢ Dⁿ` lie in the shells `2⁻¹ ≤ ‖y‖ ≤ 1`. -/
lemma sigma_sphere_subset_shell :
    {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | ‖(p.2 : Fin n → ℝ)‖ = 1} ⊆
      {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} :=
  fun _ hp ↦ (show (2 : ℝ)⁻¹ ≤ 1 by norm_num).trans_eq (Eq.symm hp)

private lemma mapsTo_sphere_shell :
    MapsTo (𝟙 (TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)))
      {p | ‖(p.2 : Fin n → ℝ)‖ = 1} {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} :=
  fun _ (hp : _ = _) ↦ (show (2 : ℝ)⁻¹ < 1 by norm_num).trans_eq hp.symm

private lemma mapsTo_shell_sphere :
    MapsTo (TopCat.ofHom (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
      (Y := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)) ((sigmaRadialPush ι n).curry 1))
      {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} {p | ‖(p.2 : Fin n → ℝ)‖ = 1} :=
  fun _ (hp : _ < _) ↦ norm_sigmaRadialHomotopy_one ι n hp.le

/-- The inclusion of pairs `∐ᵢ (Dⁿ, Sⁿ⁻¹) ⟶ ∐ᵢ (Dⁿ, shell)`. -/
private def sigmaDiskPairToShellPair : sigmaDiskPair ι n ⟶ sigmaShellPair ι n :=
  TopPair.ofSubsetMap _ (mapsTo_sphere_shell ι n)

/-- The end of the radial deformation, as a map of pairs `∐ᵢ (Dⁿ, shell) ⟶ ∐ᵢ (Dⁿ, Sⁿ⁻¹)`. -/
private def sigmaShellPairToDiskPair : sigmaShellPair ι n ⟶ sigmaDiskPair ι n :=
  TopPair.ofSubsetMap _ (mapsTo_shell_sphere ι n)

/-- The radial deformation, run backwards, is a homotopy from the end of the deformation to the
identity of `∐ᵢ (Dⁿ, Sⁿ⁻¹)`: it fixes the boundary spheres. -/
private def sigmaDiskPairToShellPairHomotopy :
    TopPair.Homotopy (sigmaDiskPairToShellPair ι n ≫ sigmaShellPairToDiskPair ι n)
      (𝟙 (sigmaDiskPair ι n)) := by
  have h₁ : MapsTo (𝟙 _ ≫ TopCat.ofHom ((sigmaRadialPush ι n).curry 1))
      {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | ‖(p.2 : Fin n → ℝ)‖ = 1}
      {p | ‖(p.2 : Fin n → ℝ)‖ = 1} :=
    fun _ hp ↦ mapsTo_shell_sphere ι n (mapsTo_sphere_shell ι n hp)
  rw [sigmaDiskPairToShellPair, sigmaShellPairToDiskPair, ← TopPair.ofSubsetMap_comp _ _ _ _ h₁,
    ← TopPair.ofSubsetMap_id (fun _ hx ↦ hx)]
  refine TopPair.ofSubsetHomotopy (sigmaRadialHomotopy ι n).symm fun t p hp ↦ ?_
  -- `ofSubsetHomotopy` sees the homotopy through the `TopCat` composite `𝟙 _ ≫ _`, so its
  -- `symm_apply` lemma does not match syntactically; restate the goal on the deformation.
  change ‖((sigmaRadialHomotopy ι n (σ t, p)).2 : Fin n → ℝ)‖ = 1
  rw [coe_sigmaRadialHomotopy_apply, radialPush_of_norm_eq_one (by norm_num) (by norm_num) _ hp]
  exact hp

/-- The radial deformation, run backwards, is a homotopy from the end of the deformation to the
identity of `∐ᵢ (Dⁿ, shell)`: it does not decrease norms, so it keeps the shells inside
themselves. -/
private def sigmaShellPairToDiskPairHomotopy :
    TopPair.Homotopy (sigmaShellPairToDiskPair ι n ≫ sigmaDiskPairToShellPair ι n)
      (𝟙 (sigmaShellPair ι n)) := by
  have h₂ : MapsTo (TopCat.ofHom ((sigmaRadialPush ι n).curry 1) ≫ 𝟙 _)
      {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖}
      {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} :=
    fun _ hp ↦ mapsTo_sphere_shell ι n (mapsTo_shell_sphere ι n hp)
  rw [sigmaDiskPairToShellPair, sigmaShellPairToDiskPair, ← TopPair.ofSubsetMap_comp _ _ _ _ h₂,
    ← TopPair.ofSubsetMap_id (fun _ hx ↦ hx)]
  refine TopPair.ofSubsetHomotopy (sigmaRadialHomotopy ι n).symm fun t p (hp : _ < _) ↦ ?_
  -- As above, restate the goal on the deformation itself.
  change 2⁻¹ < ‖((sigmaRadialHomotopy ι n (σ t, p)).2 : Fin n → ℝ)‖
  exact hp.trans_le (norm_le_norm_sigmaRadialHomotopy ι n _ p)

private lemma isIso_singularHomologyMap_sigmaDiskPairToShellPair
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Preadditive A]
    [CategoryWithHomology A] (R : A) (k : ℕ) :
    IsIso ((sigmaDiskPair ι n).singularHomologyMap (sigmaDiskPairToShellPair ι n) R k) :=
  TopPair.isIso_singularHomologyMap _ (sigmaShellPairToDiskPair ι n)
    (sigmaDiskPairToShellPairHomotopy ι n) (sigmaShellPairToDiskPairHomotopy ι n) R k

/-- The inclusion of the open balls into the disks, as a map of pairs
`∐ᵢ (open ball, open shell) ⟶ ∐ᵢ (Dⁿ, shell)`. -/
private def sigmaOpenShellPairToShellPair : sigmaOpenShellPair ι n ⟶ sigmaShellPair ι n :=
  TopPair.ofHom (TopCat.ofHom ⟨Sigma.map id fun _ ↦ inclusion ball_subset_closedBall,
      continuous_sigma_map.2 fun _ ↦ continuous_inclusion ball_subset_closedBall⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨Sigma.map id (fun _ ↦ inclusion ball_subset_closedBall) p.val,
        p.property⟩,
      (continuous_sigma_map.2 fun _ ↦ continuous_inclusion ball_subset_closedBall).comp
        continuous_subtypeVal |>.subtype_mk _⟩)
    rfl

/-- The first component of `sigmaOpenShellPairToShellPair` is the inclusion of the open balls into
the disks, by definition. -/
private lemma coe_fst_sigmaOpenShellPairToShellPair :
    ⇑(ConcreteCategory.hom (TopPair.Hom.fst (sigmaOpenShellPairToShellPair ι n))) =
      @Sigma.map ι ι (fun _ ↦ ball (0 : Fin n → ℝ) 1) (fun _ ↦ closedBall (0 : Fin n → ℝ) 1) id
        fun _ ↦ inclusion ball_subset_closedBall :=
  rfl

/-- The open balls fill the disks of `∐ᵢ Dⁿ` outside the boundary spheres. -/
private lemma range_fst_sigmaOpenShellPairToShellPair :
    Set.range (TopPair.Hom.fst (sigmaOpenShellPairToShellPair ι n)) =
      {p | ‖(p.2 : Fin n → ℝ)‖ < 1} := by
  ext ⟨i, y⟩
  refine ⟨?_, fun (hy : ‖(y : Fin n → ℝ)‖ < 1) ↦ ⟨⟨i, y, mem_ball_zero_iff.2 hy⟩, rfl⟩⟩
  rintro ⟨⟨j, z⟩, h⟩
  rw [coe_fst_sigmaOpenShellPairToShellPair, Sigma.map_mk] at h
  obtain ⟨rfl, hzy⟩ := Sigma.mk.inj_iff.1 h
  rw [← eq_of_heq hzy]
  exact mem_ball_zero_iff.1 z.property

/-- The hypotheses of excision for `∐ᵢ (open ball, open shell) ⟶ ∐ᵢ (Dⁿ, shell)`: the map is an open
embedding whose subspace is the full preimage of the shells, the shells are open, and together
with the open balls they cover the disks. -/
private lemma excisive_sigmaOpenShellPairToShellPair :
    IsOpenEmbedding (TopPair.Hom.fst (sigmaOpenShellPairToShellPair ι n)) ∧
      (∀ x, TopPair.Hom.fst (sigmaOpenShellPairToShellPair ι n) x ∈
          Set.range (sigmaShellPair ι n).map → x ∈ Set.range (sigmaOpenShellPair ι n).map) ∧
      IsOpen (Set.range (sigmaShellPair ι n).map) ∧
      Set.range (TopPair.Hom.fst (sigmaOpenShellPairToShellPair ι n)) ∪
        Set.range (sigmaShellPair ι n).map = univ := by
  refine ⟨⟨?_, ?_⟩, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [coe_fst_sigmaOpenShellPairToShellPair, isEmbedding_sigmaMap Function.injective_id]
    exact fun _ ↦ IsEmbedding.inclusion _
  · rw [range_fst_sigmaOpenShellPairToShellPair]
    exact isOpen_lt (continuous_norm_sigma_snd ι n) continuous_const
  · rw [TopPair.range_ofSubset_map, coe_fst_sigmaOpenShellPairToShellPair] at hx
    rw [TopPair.range_ofSubset_map]
    obtain ⟨i, y⟩ := x
    -- Both shells are cut out by the norm of the coordinate, which the inclusion of the open
    -- balls into the disks leaves unchanged.
    rw [Sigma.map_mk] at hx
    change 2⁻¹ < ‖((inclusion ball_subset_closedBall y : closedBall (0 : Fin n → ℝ) 1) :
      Fin n → ℝ)‖ at hx
    rw [coe_inclusion] at hx
    exact hx
  · rw [TopPair.range_ofSubset_map]
    exact isOpen_lt continuous_const (continuous_norm_sigma_snd ι n)
  · rw [range_fst_sigmaOpenShellPairToShellPair, TopPair.range_ofSubset_map]
    refine eq_univ_of_forall fun (p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1) ↦ ?_
    rcases lt_or_ge ‖(p.2 : Fin n → ℝ)‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr (show 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖ by linarith)

/-- **Excision along an open embedding** for relative singular homology, in the form of
`TopPair.isIso_directCohomologyMap_of_isOpenEmbedding`: the image of `f` and the subspace of `Q`
are the open cover of `TopPair.isIso_singularHomologyMap_of_open_cover`. -/
private lemma isIso_singularHomologyMap_of_isOpenEmbedding {A : Type u} [Category.{v} A]
    [HasCoproducts.{w} A] [Abelian A] (R : A) {P Q : TopPair.{w}} (f : P ⟶ Q)
    (hf : IsOpenEmbedding (TopPair.Hom.fst f))
    (hsnd : ∀ x, TopPair.Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map)
    (hB : IsOpen (Set.range Q.map))
    (hcov : Set.range (TopPair.Hom.fst f) ∪ Set.range Q.map = univ) (k : ℕ) :
    IsIso (P.singularHomologyMap f R k) :=
  TopPair.isIso_singularHomologyMap_of_open_cover R f hf.isEmbedding hsnd
    (fun b ↦ cond b (Set.range (TopPair.Hom.fst f)) (Set.range Q.map))
    (Bool.forall_bool.2 ⟨hB, hf.isOpen_range⟩) (union_eq_iUnion.symm.trans hcov)
    (Bool.forall_bool.2 ⟨Or.inl subset_rfl, Or.inr subset_rfl⟩) k

/-- **Excision of the boundary spheres** from `∐ᵢ (Dⁿ, shell)`. -/
private lemma isIso_singularHomologyMap_sigmaOpenShellPairToShellPair
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (k : ℕ) :
    IsIso ((sigmaOpenShellPair ι n).singularHomologyMap
      (sigmaOpenShellPairToShellPair ι n) R k) :=
  have ⟨hf, hsnd, hB, hcov⟩ := excisive_sigmaOpenShellPairToShellPair ι n
  isIso_singularHomologyMap_of_isOpenEmbedding R _ hf hsnd hB hcov k

end DiskPair

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The characteristic maps of the `n`-cells of a relative CW complex, assembled into one map
`∐ⱼ Dⁿ ⟶ X` from the disjoint union of the closed unit balls of `Fin n → ℝ`, one for each
`n`-cell. -/
def sigmaCellMap (n : ℕ) : C(Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1, X) where
  toFun q := map n q.1 q.2
  continuous_toFun := continuous_sigma fun i ↦ (continuousOn n i).domRestrict

omit [T2Space X] in
@[simp]
lemma sigmaCellMap_apply (n : ℕ) (q : Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1) :
    sigmaCellMap C n q = map n q.1 q.2 :=
  (rfl)

/-- `TauCeti.sigmaCellMap`, with its values in the `n`-skeleton `Xⁿ = skeletonLT C (n + 1)`. -/
private def sigmaCharacteristicMap (n : ℕ) :
    C(Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1, skeletonLT C ((n + 1 : ℕ) : ℕ∞)) where
  toFun p := ⟨sigmaCellMap C n p, map_mem_skeletonLT_succ p.1
      (mem_closedBall_zero_iff.1 p.2.property)⟩
  continuous_toFun := (sigmaCellMap C n).continuous.subtype_mk _

/-- **The characteristic maps of the `n`-cells, as a map of pairs** `∐ⱼ (Dⁿ, Sⁿ⁻¹) ⟶ (Xⁿ, Xⁿ⁻¹)`
from `TauCeti.sigmaDiskPair` to the skeletal pair `TauCeti.skeletonPair C n`.  The boundary
sphere of each disk lands in `Xⁿ⁻¹ = skeletonLT C n` because the frontier of an `n`-cell does. -/
def characteristicPairMap (n : ℕ) : sigmaDiskPair (cell C n) n ⟶ skeletonPair C n :=
  TopPair.ofHom (TopCat.ofHom (sigmaCharacteristicMap C n))
    (TopCat.ofHom ⟨fun p ↦ ⟨map n p.val.1 p.val.2, cellFrontier_subset_skeletonLT n p.val.1
      ⟨p.val.2, mem_sphere_zero_iff_norm.2 p.property, rfl⟩⟩,
      (continuous_subtypeVal.comp ((sigmaCharacteristicMap C n).continuous.comp
        continuous_subtypeVal)).subtype_mk _⟩)
    rfl

@[simp]
lemma characteristicPairMap_fst_apply (n : ℕ)
    (p : Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1) :
    (ConcreteCategory.hom (Y := TopCat.of (skeletonLT C (n + 1)))
      (TopPair.Hom.fst (characteristicPairMap C n)) p).val = map n p.1 p.2 :=
  (rfl)

lemma characteristicPairMap_snd_apply (n : ℕ)
    (p : {p : Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1 // ‖(p.2 : Fin n → ℝ)‖ = 1}) :
    (ConcreteCategory.hom (Y := TopCat.of (skeletonLT C n))
      (TopPair.Hom.snd (characteristicPairMap C n)) p).val = map n p.val.1 p.val.2 :=
  (rfl)

/-- The characteristic maps, as a map of pairs from the disks relative to their open shells to the
`n`-skeleton relative to `TauCeti.skeletonOpenNeighborhood C n`. -/
private def sigmaShellPairToOpenNeighborhoodPair (n : ℕ) :
    sigmaShellPair (cell C n) n ⟶ skeletonOpenNeighborhoodPair C n :=
  TopPair.ofHom (TopCat.ofHom (sigmaCharacteristicMap C n))
    (TopCat.ofHom ⟨fun p ↦ ⟨map n p.val.1 p.val.2, (map_mem_skeletonOpenNeighborhood_iff p.val.1
      (mem_closedBall_zero_iff.1 p.val.2.property)).2 p.property⟩,
      (continuous_subtypeVal.comp ((sigmaCharacteristicMap C n).continuous.comp
        continuous_subtypeVal)).subtype_mk _⟩)
    rfl

/-- On the open balls the characteristic maps have image the union of the open `n`-cells, the
complement of `Xⁿ⁻¹` in `Xⁿ`. -/
private lemma range_fst_sigmaOpenShellPairToOpenNeighborhoodPair (n : ℕ) :
    Set.range (TopPair.Hom.fst (sigmaOpenShellPairToShellPair (cell C n) n ≫
        sigmaShellPairToOpenNeighborhoodPair C n)) =
      (Subtype.val ⁻¹' (skeletonLT C n : Set X))ᶜ := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨⟨j, y⟩, rfl⟩
    exact map_notMem_skeletonLT j (mem_ball_zero_iff.1 y.property)
  · -- A point of `Xⁿ` outside `Xⁿ⁻¹` lies in an open `n`-cell.
    obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.1 x.property
    · exact (hx hx').elim
    · exact ⟨⟨j, y, mem_ball_zero_iff.2 hy⟩, Subtype.ext hxy⟩

/-- The hypotheses of excision of `Xⁿ⁻¹` from `(Xⁿ, TauCeti.skeletonOpenNeighborhood C n)`, read
through the characteristic maps of the open `n`-cells: on the open balls these are an open
embedding whose subspace is the full preimage of `TauCeti.skeletonOpenNeighborhood C n`, which is
open, and together with the open `n`-cells covers `Xⁿ`. -/
private lemma excisive_sigmaOpenShellPairToOpenNeighborhoodPair (n : ℕ) :
    IsOpenEmbedding (TopPair.Hom.fst (sigmaOpenShellPairToShellPair (cell C n) n ≫
        sigmaShellPairToOpenNeighborhoodPair C n)) ∧
      (∀ x, TopPair.Hom.fst (sigmaOpenShellPairToShellPair (cell C n) n ≫
          sigmaShellPairToOpenNeighborhoodPair C n) x ∈
          Set.range (skeletonOpenNeighborhoodPair C n).map →
        x ∈ Set.range (sigmaOpenShellPair (cell C n) n).map) ∧
      IsOpen (Set.range (skeletonOpenNeighborhoodPair C n).map) ∧
      Set.range (TopPair.Hom.fst (sigmaOpenShellPairToShellPair (cell C n) n ≫
          sigmaShellPairToOpenNeighborhoodPair C n)) ∪
        Set.range (skeletonOpenNeighborhoodPair C n).map = univ := by
  have hsub : (⋃ j : cell C n, openCell (C := C) n j) ⊆
      (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
    rw [← skeletonLT_succ_diff_skeletonLT n]
    exact sdiff_subset
  refine ⟨⟨?_, ?_⟩, fun ⟨j, y⟩ hy ↦ ?_, ?_, ?_⟩
  · -- On the open balls the characteristic maps are a homeomorphism onto the open `n`-cells.
    have h : ⇑(ConcreteCategory.hom (TopPair.Hom.fst
        (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToOpenNeighborhoodPair C n))) =
        inclusion hsub ∘ iUnionOpenCellHomeomorph (C := C) n := by
      funext p
      exact Subtype.ext (iUnionOpenCellHomeomorph_apply n p).symm
    rw [h]
    exact (IsEmbedding.inclusion hsub).comp (iUnionOpenCellHomeomorph (C := C) n).isEmbedding
  · rw [range_fst_sigmaOpenShellPairToOpenNeighborhoodPair]
    exact ((skeletonLT C n).closed.preimage continuous_subtypeVal).isOpen_compl
  · rw [TopPair.range_ofInclusion_map] at hy
    -- The first component of the composite sends `⟨j, y⟩` to `map n j y` by definition.
    have hy' : map n j y ∈ skeletonOpenNeighborhood C n := hy
    rw [map_mem_skeletonOpenNeighborhood_iff j (mem_ball_zero_iff.1 y.property).le] at hy'
    exact ⟨⟨⟨j, y⟩, hy'⟩, rfl⟩
  · rw [TopPair.range_ofInclusion_map]
    exact isOpen_preimage_val_skeletonOpenNeighborhood C n
  · rw [range_fst_sigmaOpenShellPairToOpenNeighborhoodPair, TopPair.range_ofInclusion_map]
    refine eq_univ_of_forall fun (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) ↦ ?_
    by_cases hx : (x : X) ∈ (skeletonLT C n : Set X)
    · exact Or.inr (skeletonLT_subset_skeletonOpenNeighborhood n hx)
    · exact Or.inl hx

/-- **Excision of `Xⁿ⁻¹`** from `(Xⁿ, TauCeti.skeletonOpenNeighborhood C n)`, read through the
characteristic maps of the open `n`-cells. -/
private lemma isIso_singularHomologyMap_sigmaOpenShellPairToOpenNeighborhoodPair
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (n k : ℕ) :
    IsIso ((sigmaOpenShellPair (cell C n) n).singularHomologyMap
      (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToOpenNeighborhoodPair C n)
      R k) :=
  have ⟨hf, hsnd, hB, hcov⟩ := excisive_sigmaOpenShellPairToOpenNeighborhoodPair C n
  isIso_singularHomologyMap_of_isOpenEmbedding R _ hf hsnd hB hcov k

/-- The square of pairs comparing the characteristic maps with their thickened versions: the
characteristic maps followed by the thickening of the skeletal pair are the thickening of the disk
pairs followed by the thickened characteristic maps. -/
private lemma characteristicPairMap_comp_skeletonPairToOpenNeighborhood (n : ℕ) :
    characteristicPairMap C n ≫ skeletonPairToOpenNeighborhood C n =
      sigmaDiskPairToShellPair (cell C n) n ≫ sigmaShellPairToOpenNeighborhoodPair C n := by
  ext x : 2
  · obtain ⟨⟨j, y⟩, hy⟩ := x
    have ha :
        (TopPair.Hom.snd (sigmaDiskPairToShellPair (cell C n) n) ⟨⟨j, y⟩, hy⟩).val = ⟨j, y⟩ :=
      TopPair.ofSubsetMap_snd_apply _ _ _
    exact Subtype.ext ((skeletonPairToOpenNeighborhood_snd_apply C n _).trans (congrArg
      (fun p : Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1 ↦ map n p.1 p.2) ha.symm))
  · exact (skeletonPairToOpenNeighborhood_fst_apply C n _).trans (congrArg
      (TopPair.Hom.fst (sigmaShellPairToOpenNeighborhoodPair C n))
      (TopPair.ofSubsetMap_fst_apply _ (mapsTo_sphere_shell (cell C n) n) x)).symm

section

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **The characteristic maps of the `n`-cells induce isomorphisms
`Hₖ(∐ⱼ (Dⁿ, Sⁿ⁻¹)) ≅ Hₖ(Xⁿ, Xⁿ⁻¹)` on relative singular homology**, in every degree `k`. -/
instance isIso_singularHomologyMap_characteristicPairMap (n k : ℕ) :
    IsIso ((sigmaDiskPair (cell C n) n).singularHomologyMap (characteristicPairMap C n) R k) := by
  -- Thicken the subspaces on both sides: the square of pairs commutes, the thickening of the
  -- skeletal pair and of the disks are isomorphisms, and so is the thickened characteristic map,
  -- by excision on both sides.
  have hsq := characteristicPairMap_comp_skeletonPairToOpenNeighborhood C n
  have := isIso_singularHomologyMap_sigmaOpenShellPairToOpenNeighborhoodPair C R n k
  rw [TopPair.singularHomologyMap_comp] at this
  have := isIso_singularHomologyMap_sigmaOpenShellPairToShellPair (cell C n) n R k
  have := IsIso.of_isIso_comp_left
    ((sigmaOpenShellPair (cell C n) n).singularHomologyMap
      (sigmaOpenShellPairToShellPair (cell C n) n) R k)
    ((sigmaShellPair (cell C n) n).singularHomologyMap
      (sigmaShellPairToOpenNeighborhoodPair C n) R k)
  have := isIso_singularHomologyMap_sigmaDiskPairToShellPair (cell C n) n R k
  have := isIso_singularHomologyMap_skeletonPairToOpenNeighborhood C R n k
  have hcomp : IsIso ((sigmaDiskPair (cell C n) n).singularHomologyMap
      (characteristicPairMap C n ≫ skeletonPairToOpenNeighborhood C n) R k) := by
    rw [hsq, TopPair.singularHomologyMap_comp]
    infer_instance
  rw [TopPair.singularHomologyMap_comp] at hcomp
  exact IsIso.of_isIso_comp_right _
    ((skeletonPair C n).singularHomologyMap (skeletonPairToOpenNeighborhood C n) R k)

/-- The cellular chain group `Hₙ(Xⁿ, Xⁿ⁻¹)` is the relative singular homology of the disjoint
union `∐ⱼ (Dⁿ, Sⁿ⁻¹)` of one disk pair for each `n`-cell; the inverse is induced by the
characteristic maps `TauCeti.characteristicPairMap C n`. -/
def cellularChainGroupIsoSigmaDiskPair (n : ℕ) :
    cellularChainGroup C R n ≅ (sigmaDiskPair (cell C n) n).singularHomology R n :=
  (asIso ((sigmaDiskPair (cell C n) n).singularHomologyMap (characteristicPairMap C n) R n)).symm

@[simp]
lemma cellularChainGroupIsoSigmaDiskPair_inv (n : ℕ) :
    (cellularChainGroupIsoSigmaDiskPair C R n).inv =
      (sigmaDiskPair (cell C n) n).singularHomologyMap (characteristicPairMap C n) R n :=
  (rfl)

end

/-- The thickening of the skeletal pair is the identity of `Xⁿ`, so the local coefficient system
it pulls `L` back to is `L`, up to the canonical isomorphism. -/
private def pullbackSkeletonPairToOpenNeighborhoodIso {R : Type u} [Ring R] (n : ℕ)
    (L : LocalCoefficientSystem.{u, w, v} R (skeletonPair C n).fst) :
    (LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (skeletonPairToOpenNeighborhood C n)).hom).obj L ≅ L :=
  eqToIso (congrArg (fun g ↦ (LocalCoefficientSystem.pullback g).obj L)
    (ContinuousMap.ext (skeletonPairToOpenNeighborhood_fst_apply C n) :
      (TopPair.Hom.fst (skeletonPairToOpenNeighborhood C n)).hom = ContinuousMap.id _)) ≪≫
    (LocalCoefficientSystem.pullbackIdIso _).app L

section LocalCoefficients

open LocalCoefficientSystem

variable {R : Type u} [Ring R]

/-- **Excision along an open embedding** for relative homology with local coefficients, in the
form of `TopPair.isIso_directCohomologyMap_of_isOpenEmbedding`: the image of `f` and the subspace
of `Q` are the open cover of `TopPair.isIso_twistedHomologyMap_of_open_cover`. -/
private lemma isIso_twistedHomologyMap_of_isOpenEmbedding {P Q : TopPair.{w}} (f : P ⟶ Q)
    (L : LocalCoefficientSystem.{u, w, max w v} R Q.fst)
    (hf : IsOpenEmbedding (TopPair.Hom.fst f))
    (hsnd : ∀ x, TopPair.Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map)
    (hB : IsOpen (Set.range Q.map))
    (hcov : Set.range (TopPair.Hom.fst f) ∪ Set.range Q.map = univ) (k : ℕ) :
    IsIso (TopPair.twistedHomologyMap f L k) :=
  TopPair.isIso_twistedHomologyMap_of_open_cover f L hf.isEmbedding hsnd
    (fun b ↦ cond b (Set.range (TopPair.Hom.fst f)) (Set.range Q.map))
    (Bool.forall_bool.2 ⟨hB, hf.isOpen_range⟩) (union_eq_iUnion.symm.trans hcov)
    (Bool.forall_bool.2 ⟨Or.inl subset_rfl, Or.inr subset_rfl⟩) k

/-- The thickening `∐ᵢ (Dⁿ, Sⁿ⁻¹) ⟶ ∐ᵢ (Dⁿ, shell)` induces isomorphisms on relative homology with
local coefficients: the radial deformation supplies a homotopy inverse. -/
private lemma isIso_twistedHomologyMap_sigmaDiskPairToShellPair (ι : Type w) (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, max w v} R (sigmaShellPair ι n).fst) :
    IsIso (TopPair.twistedHomologyMap (sigmaDiskPairToShellPair ι n) L k) :=
  isIso_relativeTwistedHomologyMap_of_homotopyInverse L _ (sigmaShellPairToDiskPair ι n)
    ⟨sigmaDiskPairToShellPairHomotopy ι n⟩ ⟨sigmaShellPairToDiskPairHomotopy ι n⟩ k

/-- **Excision of the boundary spheres** from `∐ᵢ (Dⁿ, shell)`, with local coefficients. -/
private lemma isIso_twistedHomologyMap_sigmaOpenShellPairToShellPair (ι : Type w) (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, max w v} R (sigmaShellPair ι n).fst) :
    IsIso (TopPair.twistedHomologyMap (sigmaOpenShellPairToShellPair ι n) L k) :=
  have ⟨hf, hsnd, hB, hcov⟩ := excisive_sigmaOpenShellPairToShellPair ι n
  isIso_twistedHomologyMap_of_isOpenEmbedding _ L hf hsnd hB hcov k

/-- **Excision of `Xⁿ⁻¹`** from `(Xⁿ, TauCeti.skeletonOpenNeighborhood C n)`, read through the
characteristic maps of the open `n`-cells, with local coefficients. -/
private lemma isIso_twistedHomologyMap_sigmaOpenShellPairToOpenNeighborhoodPair (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, max w v} R (skeletonOpenNeighborhoodPair C n).fst) :
    IsIso (TopPair.twistedHomologyMap
      (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToOpenNeighborhoodPair C n)
      L k) :=
  have ⟨hf, hsnd, hB, hcov⟩ := excisive_sigmaOpenShellPairToOpenNeighborhoodPair C n
  isIso_twistedHomologyMap_of_isOpenEmbedding _ L hf hsnd hB hcov k

/-- **The characteristic maps of the `n`-cells induce isomorphisms on relative homology with local
coefficients**: for every local coefficient system `L` on the `n`-skeleton `Xⁿ`, the map
`Hₖ(∐ⱼ (Dⁿ, Sⁿ⁻¹); χ*L) ⟶ Hₖ(Xⁿ, Xⁿ⁻¹; L)` induced by the characteristic maps `χ` is an
isomorphism in every degree `k`. -/
instance isIso_twistedHomologyMap_characteristicPairMap (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, max w v} R (skeletonPair C n).fst) :
    IsIso (TopPair.twistedHomologyMap (characteristicPairMap C n) L k) := by
  -- As for constant coefficients, thicken the subspaces on both sides and use excision. The
  -- thickened skeletal pair has the same ambient space `Xⁿ`, so `L` is a system on it as well.
  let L' : LocalCoefficientSystem.{u, w, max w v} R (skeletonOpenNeighborhoodPair C n).fst := L
  -- The thickened characteristic map is an isomorphism, by excision on both sides.
  have hb : IsIso (TopPair.twistedHomologyMap (sigmaShellPairToOpenNeighborhoodPair C n) L' k) := by
    have h := isIso_twistedHomologyMap_sigmaOpenShellPairToOpenNeighborhoodPair C n k L'
    rw [TopPair.twistedHomologyMap_comp] at h
    have := isIso_twistedHomologyMap_sigmaOpenShellPairToShellPair (cell C n) n k
      ((LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (sigmaShellPairToOpenNeighborhoodPair C n)).hom).obj L')
    rwa [isIso_comp_left_iff, isIso_comp_left_iff] at h
  -- Hence so is the composite through the thickened disk pairs, which is the composite of the
  -- characteristic maps with the thickening of the skeletal pair.
  have hcomp : IsIso (TopPair.twistedHomologyMap
      (characteristicPairMap C n ≫ skeletonPairToOpenNeighborhood C n) L' k) := by
    rw [characteristicPairMap_comp_skeletonPairToOpenNeighborhood, TopPair.twistedHomologyMap_comp]
    have := isIso_twistedHomologyMap_sigmaDiskPairToShellPair (cell C n) n k
      ((LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (sigmaShellPairToOpenNeighborhoodPair C n)).hom).obj L')
    infer_instance
  rw [TopPair.twistedHomologyMap_comp] at hcomp
  have := isIso_twistedHomologyMap_skeletonPairToOpenNeighborhood C n k L'
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at hcomp
  -- The system the thickening of the skeletal pair pulls `L` back to is `L`, up to the canonical
  -- isomorphism, which the homology maps are natural in.
  exact (TopPair.isIso_twistedHomologyMap_iff_of_iso (characteristicPairMap C n) _
    (pullbackSkeletonPairToOpenNeighborhoodIso C n L) k).1 hcomp

end LocalCoefficients

section DirectCohomology

/-! ### Relative cohomology with values in a local system -/

open LocalCoefficientSystem

variable {R : Type u} [Ring R]

/-- **Excision of the boundary spheres** from `∐ᵢ (Dⁿ, shell)`, with values in a local system. -/
private lemma quasiIso_directCochainComplexMap_sigmaOpenShellPairToShellPair (ι : Type w) (n : ℕ)
    (L : LocalCoefficientSystem.{u, w, max u w v} R (sigmaShellPair ι n).fst) :
    QuasiIso (TopPair.directCochainComplexMap (sigmaOpenShellPairToShellPair ι n) L) :=
  have ⟨hf, hsnd, hB, hcov⟩ := excisive_sigmaOpenShellPairToShellPair ι n
  TopPair.quasiIso_directCochainComplexMap_of_isOpenEmbedding.{u, w, v} L hf hsnd hB hcov

/-- **Excision of `Xⁿ⁻¹`** from `(Xⁿ, TauCeti.skeletonOpenNeighborhood C n)`, read through the
characteristic maps of the open `n`-cells, with values in a local system. -/
private lemma quasiIso_directCochainComplexMap_sigmaOpenShellPairToOpenNeighborhoodPair (n : ℕ)
    (L : LocalCoefficientSystem.{u, w, max u w v} R (skeletonOpenNeighborhoodPair C n).fst) :
    QuasiIso (TopPair.directCochainComplexMap
      (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToOpenNeighborhoodPair C n) L) :=
  have ⟨hf, hsnd, hB, hcov⟩ := excisive_sigmaOpenShellPairToOpenNeighborhoodPair C n
  TopPair.quasiIso_directCochainComplexMap_of_isOpenEmbedding.{u, w, v} L hf hsnd hB hcov

/-- **The characteristic maps of the `n`-cells induce quasi-isomorphisms of relative cochains with
values in a local system**: for every local coefficient system `L` on the `n`-skeleton `Xⁿ`, the
map `C*(Xⁿ, Xⁿ⁻¹; L) ⟶ C*(∐ⱼ (Dⁿ, Sⁿ⁻¹); χ*L)` induced by the characteristic maps `χ` is a
quasi-isomorphism. -/
theorem quasiIso_directCochainComplexMap_characteristicPairMap (n : ℕ)
    (L : LocalCoefficientSystem.{u, w, max u w v} R (skeletonPair C n).fst) :
    QuasiIso (TopPair.directCochainComplexMap (characteristicPairMap C n) L) := by
  -- The open thickening of the skeletal pair has the same ambient space `Xⁿ`, so `L` is a system
  -- on it as well.
  let L' : LocalCoefficientSystem.{u, w, max u w v} R (skeletonOpenNeighborhoodPair C n).fst := L
  -- The thickened characteristic map is a quasi-isomorphism, by excision on both sides.
  have hg : QuasiIso (TopPair.directCochainComplexMap
      (sigmaShellPairToOpenNeighborhoodPair C n) L') := by
    have h :=
      quasiIso_directCochainComplexMap_sigmaOpenShellPairToOpenNeighborhoodPair.{w, v, u} C n L'
    have := quasiIso_directCochainComplexMap_sigmaOpenShellPairToShellPair.{w, v, u}
      (cell C n) n ((LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (sigmaShellPairToOpenNeighborhoodPair C n)).hom).obj L')
    rw [TopPair.directCochainComplexMap_comp] at h
    exact (quasiIso_iff_comp_right _ _).1 h
  -- The thickenings of the disk pairs and of the skeletal pair are homotopy equivalences.
  have hj : QuasiIso (TopPair.directCochainComplexMap
      (sigmaDiskPairToShellPair (cell C n) n) ((LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (sigmaShellPairToOpenNeighborhoodPair C n)).hom).obj L')) :=
    ⟨fun k ↦ (quasiIsoAt_iff_isIso_homologyMap _ k).2
      (TopPair.isIso_directCohomologyMap_of_homotopyInverse.{u, w, max u v} _ _
        (sigmaShellPairToDiskPair (cell C n) n)
        ⟨sigmaDiskPairToShellPairHomotopy (cell C n) n⟩
        ⟨sigmaShellPairToDiskPairHomotopy (cell C n) n⟩ k)⟩
  have hi : QuasiIso (TopPair.directCochainComplexMap
      (skeletonPairToOpenNeighborhood C n) L') :=
    ⟨fun k ↦ (quasiIsoAt_iff_isIso_homologyMap _ k).2
      (isIso_directCohomologyMap_skeletonPairToOpenNeighborhood.{w, max u v, u} C n k L')⟩
  -- Hence the characteristic map is a quasi-isomorphism with values in the pullback of `L` along
  -- the thickening of the skeletal pair.
  have hcomp : QuasiIso (TopPair.directCochainComplexMap
      (characteristicPairMap C n ≫ skeletonPairToOpenNeighborhood C n) L') := by
    rw [characteristicPairMap_comp_skeletonPairToOpenNeighborhood,
      TopPair.directCochainComplexMap_comp]
    infer_instance
  rw [TopPair.directCochainComplexMap_comp] at hcomp
  have hχ := (quasiIso_iff_comp_right _ _).1 ((quasiIso_iff_comp_left _ _).1 hcomp)
  -- The system the thickening of the skeletal pair pulls `L` back to is `L`, up to the canonical
  -- isomorphism, which the cochain maps are natural in.
  rw [← quasiIso_iff_comp_left ((skeletonPair C n).directCochainComplexCoefficientMap
      (pullbackSkeletonPairToOpenNeighborhoodIso C n L).hom),
    TopPair.directCochainComplexMap_naturality]
  infer_instance

/-- **The characteristic maps of the `n`-cells induce isomorphisms on relative cohomology with
values in a local system**: for every local coefficient system `L` on the `n`-skeleton `Xⁿ`, the
map `Hᵏ(Xⁿ, Xⁿ⁻¹; L) ⟶ Hᵏ(∐ⱼ (Dⁿ, Sⁿ⁻¹); χ*L)` induced by the characteristic maps `χ` is an
isomorphism in every degree `k`. -/
instance isIso_directCohomologyMap_characteristicPairMap (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, max u w v} R (skeletonPair C n).fst) :
    IsIso (TopPair.directCohomologyMap (characteristicPairMap C n) L k) := by
  have := quasiIso_directCochainComplexMap_characteristicPairMap.{w, v, u} C n L
  infer_instance

end DirectCohomology

end TauCeti
