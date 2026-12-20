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
# The characteristic maps of the `n`-cells induce isomorphisms on relative homology

For a relative CW complex, the characteristic maps of the `n`-cells assemble into a map of pairs
`TauCeti.characteristicPairMap C n : ∐ⱼ (Dⁿ, Sⁿ⁻¹) ⟶ (Xⁿ, Xⁿ⁻¹)` from the disjoint union, over
the `n`-cells `j`, of copies of the closed unit ball of `Fin n → ℝ` relative to their boundary
spheres (`TauCeti.sigmaDiskPair`) to the skeletal pair.  This map induces isomorphisms on relative
singular homology in every degree; in degree `n` it identifies the cellular chain group
`Hₙ(Xⁿ, Xⁿ⁻¹)` with the relative homology of the disjoint union of the disk pairs, through maps
of pairs rather than abstract isomorphisms.

The proof compares both pairs with their versions in which the subspace has been thickened.
On the side of the complex, `TauCeti.isIso_singularHomologyMap_skeletonPairToNeighborhood`
replaces `Xⁿ⁻¹` by its neighbourhood `TauCeti.skeletonNeighborhood C n`, obtained by removing the
inner half of every open `n`-cell.  On the side of the disks, the radial deformation
`TauCeti.radialPush 2⁻¹` replaces the boundary spheres by the shells `2⁻¹ ≤ ‖y‖ ≤ 1`.  The
characteristic maps carry the thickened disk pairs to the thickened skeletal pair, and both
thickened pairs contain the disjoint union of the open balls relative to their open shells: in the
disks this is excision of the boundary spheres, and in the complex, where the open balls map
homeomorphically onto the open `n`-cells (`TauCeti.iUnionOpenCellHomeomorph`), it is excision of
`Xⁿ⁻¹`.

The same argument applies to relative homology with local coefficients: the thickenings are
homotopy equivalences of pairs and excision holds with local coefficients, so for every local
coefficient system `L` on `Xⁿ` the characteristic maps induce isomorphisms
`Hₖ(∐ⱼ (Dⁿ, Sⁿ⁻¹); χ*L) ≅ Hₖ(Xⁿ, Xⁿ⁻¹; L)`
(`TauCeti.isIso_twistedHomologyMap_characteristicPairMap`).

So do they on relative cohomology with values in a local system,
`Hᵏ(Xⁿ, Xⁿ⁻¹; L) ≅ Hᵏ(∐ⱼ (Dⁿ, Sⁿ⁻¹); χ*L)`
(`TauCeti.isIso_directCohomologyMap_characteristicPairMap`). There excision is available only for
open subspaces (`TopPair.isIso_directCohomologyMap_of_isOpen`), so the thickened subspaces are the
open shells `2⁻¹ < ‖y‖` of the disks and `TauCeti.skeletonOpenNeighborhood C n`, which removes the
closed inner halves of the open `n`-cells.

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

/-- The disks of `TauCeti.sigmaDiskPair` relative to the shells `2⁻¹ ≤ ‖y‖ ≤ 1`. -/
private abbrev sigmaShellPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖}

/-- The open balls inside the disks of `TauCeti.sigmaDiskPair`, relative to the open shells
`2⁻¹ ≤ ‖y‖ < 1`. -/
private abbrev sigmaOpenShellPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, ball (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖}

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
      {p | ‖(p.2 : Fin n → ℝ)‖ = 1} {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} :=
  fun _ hp ↦ sigma_sphere_subset_shell ι n hp

private lemma mapsTo_shell_sphere :
    MapsTo (TopCat.ofHom (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
      (Y := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)) ((sigmaRadialPush ι n).curry 1))
      {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} {p | ‖(p.2 : Fin n → ℝ)‖ = 1} :=
  fun _ hp ↦ norm_sigmaRadialHomotopy_one ι n hp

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
      {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖}
      {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} :=
    fun _ hp ↦ mapsTo_sphere_shell ι n (mapsTo_shell_sphere ι n hp)
  rw [sigmaDiskPairToShellPair, sigmaShellPairToDiskPair, ← TopPair.ofSubsetMap_comp _ _ _ _ h₂,
    ← TopPair.ofSubsetMap_id (fun _ hx ↦ hx)]
  refine TopPair.ofSubsetHomotopy (sigmaRadialHomotopy ι n).symm fun t p hp ↦ ?_
  -- As above, restate the goal on the deformation itself.
  change 2⁻¹ ≤ ‖((sigmaRadialHomotopy ι n (σ t, p)).2 : Fin n → ℝ)‖
  rw [mem_ofPred_eq] at hp
  exact hp.trans (norm_le_norm_sigmaRadialHomotopy ι n _ p)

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

/-- The open cover of `∐ᵢ Dⁿ` by the open balls `‖y‖ < 1` and the open shells `2⁻¹ < ‖y‖`, along
which the boundary spheres are excised. -/
private def sigmaShellCover (b : Bool) : Set (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1) :=
  bif b then {p | ‖(p.2 : Fin n → ℝ)‖ < 1} else {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖}

/-- The hypotheses of excision for `∐ᵢ (open ball, open shell) ⟶ ∐ᵢ (Dⁿ, shell)` along the cover
`sigmaShellCover`: the map is an embedding whose subspace is the full preimage of the shells, and
each member of the cover lies in the shells or in the open balls. -/
private lemma excisive_sigmaOpenShellPairToShellPair :
    IsEmbedding (TopPair.Hom.fst (sigmaOpenShellPairToShellPair ι n)) ∧
      (∀ x, TopPair.Hom.fst (sigmaOpenShellPairToShellPair ι n) x ∈
          Set.range (sigmaShellPair ι n).map → x ∈ Set.range (sigmaOpenShellPair ι n).map) ∧
      (∀ b, IsOpen (sigmaShellCover ι n b)) ∧ ⋃ b, sigmaShellCover ι n b = univ ∧
      ∀ b, sigmaShellCover ι n b ⊆ Set.range (sigmaShellPair ι n).map ∨
        sigmaShellCover ι n b ⊆
          Set.range (TopPair.Hom.fst (sigmaOpenShellPairToShellPair ι n)) := by
  refine ⟨?_, ?_, fun b ↦ ?_, ?_, fun b ↦ ?_⟩
  · -- `sigmaOpenShellPairToShellPair` is built by `TopPair.ofHom` from the bundled map
    -- `Sigma.map id (inclusion _)`, so its first component is that map by definition; restating
    -- the goal exposes the `Sigma.map` form that `isEmbedding_sigmaMap` matches.
    change IsEmbedding (@Sigma.map ι ι (fun _ ↦ ball (0 : Fin n → ℝ) 1)
      (fun _ ↦ closedBall (0 : Fin n → ℝ) 1) id fun _ ↦ inclusion ball_subset_closedBall)
    rw [isEmbedding_sigmaMap Function.injective_id]
    exact fun _ ↦ IsEmbedding.inclusion _
  · rintro ⟨i, y⟩ ⟨⟨q, hqS⟩, hq⟩
    have hq' : q = ⟨i, inclusion ball_subset_closedBall y⟩ := hq
    have h : (2 : ℝ)⁻¹ ≤ ‖(y : Fin n → ℝ)‖ := by
      rw [hq'] at hqS
      exact hqS
    exact ⟨⟨⟨i, y⟩, h⟩, rfl⟩
  · cases b
    · exact isOpen_lt continuous_const (continuous_norm_sigma_snd ι n)
    · exact isOpen_lt (continuous_norm_sigma_snd ι n) continuous_const
  · refine eq_univ_of_forall fun (p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1) ↦ mem_iUnion.2 ?_
    rcases lt_or_ge ‖(p.2 : Fin n → ℝ)‖ 1 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, show 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖ by linarith⟩
  · cases b
    · exact Or.inl fun p (hp : 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖) ↦ ⟨⟨p, hp.le⟩, rfl⟩
    · exact Or.inr fun p (hp : ‖(p.2 : Fin n → ℝ)‖ < 1) ↦
        ⟨⟨p.1, (p.2 : Fin n → ℝ), mem_ball_zero_iff.2 hp⟩, rfl⟩

/-- **Excision of the boundary spheres** from `∐ᵢ (Dⁿ, shell)`. -/
private lemma isIso_singularHomologyMap_sigmaOpenShellPairToShellPair
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (k : ℕ) :
    IsIso ((sigmaOpenShellPair ι n).singularHomologyMap
      (sigmaOpenShellPairToShellPair ι n) R k) :=
  have ⟨hemb, hsnd, hU, hcov, hUf⟩ := excisive_sigmaOpenShellPairToShellPair ι n
  TopPair.isIso_singularHomologyMap_of_open_cover R _ hemb hsnd _ hU hcov hUf k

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

/-- The characteristic maps, as a map of pairs from the disks relative to their shells to the
`n`-skeleton relative to `TauCeti.skeletonNeighborhood C n`. -/
private def sigmaShellPairToNeighborhoodPair (n : ℕ) :
    sigmaShellPair (cell C n) n ⟶ skeletonNeighborhoodPair C n :=
  TopPair.ofHom (TopCat.ofHom (sigmaCharacteristicMap C n))
    (TopCat.ofHom ⟨fun p ↦ ⟨map n p.val.1 p.val.2, (map_mem_skeletonNeighborhood_iff p.val.1
      (mem_closedBall_zero_iff.1 p.val.2.property)).2 p.property⟩,
      (continuous_subtypeVal.comp ((sigmaCharacteristicMap C n).continuous.comp
        continuous_subtypeVal)).subtype_mk _⟩)
    rfl

/-- The open cover of `Xⁿ` by the complement of `Xⁿ⁻¹` and the interior of
`TauCeti.skeletonNeighborhood C n`, along which `Xⁿ⁻¹` is excised. -/
private def skeletonNeighborhoodCover (n : ℕ) (b : Bool) :
    Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
  bif b then (Subtype.val ⁻¹' (skeletonLT C n : Set X))ᶜ else
    interior (Subtype.val ⁻¹' skeletonNeighborhood C n)

/-- The hypotheses of excision of `Xⁿ⁻¹` from `(Xⁿ, TauCeti.skeletonNeighborhood C n)`, read through
the characteristic maps of the open `n`-cells, along the cover `skeletonNeighborhoodCover`. -/
private lemma excisive_sigmaOpenShellPairToNeighborhoodPair (n : ℕ) :
    IsEmbedding (TopPair.Hom.fst
        (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToNeighborhoodPair C n)) ∧
      (∀ x, TopPair.Hom.fst
          (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToNeighborhoodPair C n) x ∈
          Set.range (skeletonNeighborhoodPair C n).map →
        x ∈ Set.range (sigmaOpenShellPair (cell C n) n).map) ∧
      (∀ b, IsOpen (skeletonNeighborhoodCover C n b)) ∧
      ⋃ b, skeletonNeighborhoodCover C n b = univ ∧
      ∀ b, skeletonNeighborhoodCover C n b ⊆ Set.range (skeletonNeighborhoodPair C n).map ∨
        skeletonNeighborhoodCover C n b ⊆ Set.range (TopPair.Hom.fst
          (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToNeighborhoodPair C n)) := by
  have hsub : (⋃ j : cell C n, openCell (C := C) n j) ⊆
      (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
    rw [← skeletonLT_succ_diff_skeletonLT n]
    exact sdiff_subset
  refine ⟨?_, ?_, fun b ↦ ?_, ?_, fun b ↦ ?_⟩
  · -- On the open balls the characteristic maps are a homeomorphism onto the open `n`-cells.
    have h : ⇑(ConcreteCategory.hom (TopPair.Hom.fst
        (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToNeighborhoodPair C n))) =
        inclusion hsub ∘ iUnionOpenCellHomeomorph (C := C) n := by
      funext p
      exact Subtype.ext (iUnionOpenCellHomeomorph_apply n p).symm
    rw [h]
    exact (IsEmbedding.inclusion hsub).comp (iUnionOpenCellHomeomorph (C := C) n).isEmbedding
  · rintro ⟨j, y⟩ ⟨⟨q, hqN⟩, hq⟩
    have hy : map n j y ∈ skeletonNeighborhood C n := by
      have : q = map n j y := congrArg Subtype.val hq
      exact this ▸ hqN
    exact ⟨⟨⟨j, y⟩, (map_mem_skeletonNeighborhood_iff j (mem_ball_zero_iff.1 y.property).le).1 hy⟩,
        rfl⟩
  · cases b
    · exact isOpen_interior
    · exact ((skeletonLT C n).closed.preimage continuous_subtypeVal).isOpen_compl
  · refine eq_univ_of_forall fun (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) ↦
      mem_iUnion.2 ?_
    by_cases hx : (x : X) ∈ (skeletonLT C n : Set X)
    · exact ⟨false, skeletonLT_subset_interior_skeletonNeighborhood C n hx⟩
    · exact ⟨true, hx⟩
  · cases b
    · exact Or.inl fun (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
        (hx : x ∈ interior (Subtype.val ⁻¹' skeletonNeighborhood C n)) ↦
          ⟨⟨x.val, interior_subset (s := Subtype.val ⁻¹' skeletonNeighborhood C n) hx⟩, rfl⟩
    · -- A point of `Xⁿ` outside `Xⁿ⁻¹` lies in an open `n`-cell.
      refine Or.inr fun (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) hx ↦ ?_
      obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.1 x.property
      · exact (hx hx').elim
      · exact ⟨⟨j, y, mem_ball_zero_iff.2 hy⟩, Subtype.ext hxy⟩

/-- **Excision of `Xⁿ⁻¹`** from `(Xⁿ, TauCeti.skeletonNeighborhood C n)`, read through the
characteristic maps of the open `n`-cells. -/
private lemma isIso_singularHomologyMap_sigmaOpenShellPairToNeighborhoodPair
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (n k : ℕ) :
    IsIso ((sigmaOpenShellPair (cell C n) n).singularHomologyMap
      (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToNeighborhoodPair C n)
      R k) :=
  have ⟨hemb, hsnd, hU, hcov, hUf⟩ := excisive_sigmaOpenShellPairToNeighborhoodPair C n
  TopPair.isIso_singularHomologyMap_of_open_cover R _ hemb hsnd _ hU hcov hUf k

/-- The square of pairs comparing the characteristic maps with their thickened versions: the
characteristic maps followed by the thickening of the skeletal pair are the thickening of the disk
pairs followed by the thickened characteristic maps. -/
private lemma characteristicPairMap_comp_skeletonPairToNeighborhood (n : ℕ) :
    characteristicPairMap C n ≫ skeletonPairToNeighborhood C n =
      sigmaDiskPairToShellPair (cell C n) n ≫ sigmaShellPairToNeighborhoodPair C n := by
  ext x : 2
  · obtain ⟨⟨j, y⟩, hy⟩ := x
    have ha :
        (TopPair.Hom.snd (sigmaDiskPairToShellPair (cell C n) n) ⟨⟨j, y⟩, hy⟩).val = ⟨j, y⟩ :=
      TopPair.ofSubsetMap_snd_apply _ _ _
    exact Subtype.ext ((skeletonPairToNeighborhood_snd_apply C n _).trans (congrArg
      (fun p : Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1 ↦ map n p.1 p.2) ha.symm))
  · exact (skeletonPairToNeighborhood_fst_apply C n _).trans (congrArg
      (TopPair.Hom.fst (sigmaShellPairToNeighborhoodPair C n))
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
  have hsq := characteristicPairMap_comp_skeletonPairToNeighborhood C n
  have := isIso_singularHomologyMap_sigmaOpenShellPairToNeighborhoodPair C R n k
  rw [TopPair.singularHomologyMap_comp] at this
  have := isIso_singularHomologyMap_sigmaOpenShellPairToShellPair (cell C n) n R k
  have := IsIso.of_isIso_comp_left
    ((sigmaOpenShellPair (cell C n) n).singularHomologyMap
      (sigmaOpenShellPairToShellPair (cell C n) n) R k)
    ((sigmaShellPair (cell C n) n).singularHomologyMap (sigmaShellPairToNeighborhoodPair C n) R k)
  have := isIso_singularHomologyMap_sigmaDiskPairToShellPair (cell C n) n R k
  have := isIso_singularHomologyMap_skeletonPairToNeighborhood C R n k
  have hcomp : IsIso ((sigmaDiskPair (cell C n) n).singularHomologyMap
      (characteristicPairMap C n ≫ skeletonPairToNeighborhood C n) R k) := by
    rw [hsq, TopPair.singularHomologyMap_comp]
    infer_instance
  rw [TopPair.singularHomologyMap_comp] at hcomp
  exact IsIso.of_isIso_comp_right _
    ((skeletonPair C n).singularHomologyMap (skeletonPairToNeighborhood C n) R k)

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

section LocalCoefficients

open LocalCoefficientSystem

variable {R : Type u} [Ring R]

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
  have ⟨hemb, hsnd, hU, hcov, hUf⟩ := excisive_sigmaOpenShellPairToShellPair ι n
  TopPair.isIso_twistedHomologyMap_of_open_cover _ L hemb hsnd _ hU hcov hUf k

/-- **Excision of `Xⁿ⁻¹`** from `(Xⁿ, TauCeti.skeletonNeighborhood C n)`, read through the
characteristic maps of the open `n`-cells, with local coefficients. -/
private lemma isIso_twistedHomologyMap_sigmaOpenShellPairToNeighborhoodPair (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, max w v} R (skeletonNeighborhoodPair C n).fst) :
    IsIso (TopPair.twistedHomologyMap
      (sigmaOpenShellPairToShellPair (cell C n) n ≫ sigmaShellPairToNeighborhoodPair C n) L k) :=
  have ⟨hemb, hsnd, hU, hcov, hUf⟩ := excisive_sigmaOpenShellPairToNeighborhoodPair C n
  TopPair.isIso_twistedHomologyMap_of_open_cover _ L hemb hsnd _ hU hcov hUf k

/-- **The characteristic maps of the `n`-cells induce isomorphisms on relative homology with local
coefficients**: for every local coefficient system `L` on the `n`-skeleton `Xⁿ`, the map
`Hₖ(∐ⱼ (Dⁿ, Sⁿ⁻¹); χ*L) ⟶ Hₖ(Xⁿ, Xⁿ⁻¹; L)` induced by the characteristic maps `χ` is an
isomorphism in every degree `k`. -/
instance isIso_twistedHomologyMap_characteristicPairMap (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, max w v} R (skeletonPair C n).fst) :
    IsIso (TopPair.twistedHomologyMap (characteristicPairMap C n) L k) := by
  -- As for constant coefficients, thicken the subspaces on both sides and use excision. The
  -- thickened skeletal pair has the same ambient space `Xⁿ`, so `L` is a system on it as well.
  let L' : LocalCoefficientSystem.{u, w, max w v} R (skeletonNeighborhoodPair C n).fst := L
  -- The thickened characteristic map is an isomorphism, by excision on both sides.
  have hb : IsIso (TopPair.twistedHomologyMap (sigmaShellPairToNeighborhoodPair C n) L' k) := by
    have h := isIso_twistedHomologyMap_sigmaOpenShellPairToNeighborhoodPair C n k L'
    rw [TopPair.twistedHomologyMap_comp] at h
    have := isIso_twistedHomologyMap_sigmaOpenShellPairToShellPair (cell C n) n k
      ((LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (sigmaShellPairToNeighborhoodPair C n)).hom).obj L')
    rwa [isIso_comp_left_iff, isIso_comp_left_iff] at h
  -- Hence so is the composite through the thickened disk pairs, which is the composite of the
  -- characteristic maps with the thickening of the skeletal pair.
  have hcomp : IsIso (TopPair.twistedHomologyMap
      (characteristicPairMap C n ≫ skeletonPairToNeighborhood C n) L' k) := by
    rw [characteristicPairMap_comp_skeletonPairToNeighborhood, TopPair.twistedHomologyMap_comp]
    have := isIso_twistedHomologyMap_sigmaDiskPairToShellPair (cell C n) n k
      ((LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (sigmaShellPairToNeighborhoodPair C n)).hom).obj L')
    infer_instance
  rw [TopPair.twistedHomologyMap_comp] at hcomp
  have := isIso_twistedHomologyMap_skeletonPairToNeighborhood C n k L'
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at hcomp
  -- The thickening of the skeletal pair is the identity of `Xⁿ`, so the system it pulls `L` back
  -- to is `L`, up to the canonical isomorphism, which the homology maps are natural in.
  have hid : (TopPair.Hom.fst (skeletonPairToNeighborhood C n)).hom = ContinuousMap.id _ :=
    ContinuousMap.ext (skeletonPairToNeighborhood_fst_apply C n)
  let η : (LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (skeletonPairToNeighborhood C n)).hom).obj L' ≅ L :=
    eqToIso (congrArg (fun g ↦ (LocalCoefficientSystem.pullback g).obj L') hid) ≪≫
      (pullbackIdIso _).app L
  exact (TopPair.isIso_twistedHomologyMap_iff_of_iso (characteristicPairMap C n) _ η k).1 hcomp

end LocalCoefficients


section DirectCohomology

/-! ### Relative cohomology with values in a local system

Excision for relative cohomology with values in a local system is available for open subspaces
(`TopPair.isIso_directCohomologyMap_of_isOpen`), so the subspaces are thickened to open sets: the
shells `2⁻¹ < ‖y‖` in the disks, and `TauCeti.skeletonOpenNeighborhood C n` in `Xⁿ`. -/

open LocalCoefficientSystem

variable {R : Type u} [Ring R]

section DiskPair

variable (ι : Type w) (n : ℕ)

/-- The disks of `TauCeti.sigmaDiskPair` relative to the open shells `2⁻¹ < ‖y‖`. -/
private abbrev sigmaOpenShellDiskPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖}

/-- The open balls inside the disks of `TauCeti.sigmaDiskPair`, relative to the open shells
`2⁻¹ < ‖y‖ < 1`. -/
private abbrev sigmaBallOpenShellPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, ball (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖}

private lemma mapsTo_sphere_openShell :
    MapsTo (𝟙 (TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)))
      {p | ‖(p.2 : Fin n → ℝ)‖ = 1} {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} :=
  fun _ (hp : _ = _) ↦ (show (2 : ℝ)⁻¹ < 1 by norm_num).trans_eq hp.symm

private lemma mapsTo_openShell_sphere :
    MapsTo (TopCat.ofHom (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
      (Y := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)) ((sigmaRadialPush ι n).curry 1))
      {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} {p | ‖(p.2 : Fin n → ℝ)‖ = 1} :=
  fun _ (hp : _ < _) ↦ norm_sigmaRadialHomotopy_one ι n hp.le

/-- The inclusion of pairs `∐ᵢ (Dⁿ, Sⁿ⁻¹) ⟶ ∐ᵢ (Dⁿ, open shell)`. -/
private def sigmaDiskPairToOpenShellPair : sigmaDiskPair ι n ⟶ sigmaOpenShellDiskPair ι n :=
  TopPair.ofSubsetMap _ (mapsTo_sphere_openShell ι n)

/-- The end of the radial deformation, as a map of pairs
`∐ᵢ (Dⁿ, open shell) ⟶ ∐ᵢ (Dⁿ, Sⁿ⁻¹)`. -/
private def sigmaOpenShellPairToDiskPair : sigmaOpenShellDiskPair ι n ⟶ sigmaDiskPair ι n :=
  TopPair.ofSubsetMap _ (mapsTo_openShell_sphere ι n)

/-- The radial deformation, run backwards, is a homotopy from the end of the deformation to the
identity of `∐ᵢ (Dⁿ, Sⁿ⁻¹)`: it fixes the boundary spheres. -/
private def sigmaDiskPairToOpenShellPairHomotopy :
    TopPair.Homotopy (sigmaDiskPairToOpenShellPair ι n ≫ sigmaOpenShellPairToDiskPair ι n)
      (𝟙 (sigmaDiskPair ι n)) := by
  have h₁ : MapsTo (𝟙 _ ≫ TopCat.ofHom ((sigmaRadialPush ι n).curry 1))
      {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | ‖(p.2 : Fin n → ℝ)‖ = 1}
      {p | ‖(p.2 : Fin n → ℝ)‖ = 1} :=
    fun _ hp ↦ mapsTo_openShell_sphere ι n (mapsTo_sphere_openShell ι n hp)
  rw [sigmaDiskPairToOpenShellPair, sigmaOpenShellPairToDiskPair,
    ← TopPair.ofSubsetMap_comp _ _ _ _ h₁, ← TopPair.ofSubsetMap_id (fun _ hx ↦ hx)]
  refine TopPair.ofSubsetHomotopy (sigmaRadialHomotopy ι n).symm fun t p hp ↦ ?_
  -- `ofSubsetHomotopy` sees the homotopy through the `TopCat` composite `𝟙 _ ≫ _`, so its
  -- `symm_apply` lemma does not match syntactically; restate the goal on the deformation.
  change ‖((sigmaRadialHomotopy ι n (σ t, p)).2 : Fin n → ℝ)‖ = 1
  rw [sigmaRadialHomotopy_apply_of_norm_eq_one ι n _ hp]
  exact hp

/-- The radial deformation, run backwards, is a homotopy from the end of the deformation to the
identity of `∐ᵢ (Dⁿ, open shell)`: it does not decrease norms, so it keeps the open shells inside
themselves. -/
private def sigmaOpenShellPairToDiskPairHomotopy :
    TopPair.Homotopy (sigmaOpenShellPairToDiskPair ι n ≫ sigmaDiskPairToOpenShellPair ι n)
      (𝟙 (sigmaOpenShellDiskPair ι n)) := by
  have h₂ : MapsTo (TopCat.ofHom ((sigmaRadialPush ι n).curry 1) ≫ 𝟙 _)
      {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖}
      {p | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} :=
    fun _ hp ↦ mapsTo_sphere_openShell ι n (mapsTo_openShell_sphere ι n hp)
  rw [sigmaDiskPairToOpenShellPair, sigmaOpenShellPairToDiskPair,
    ← TopPair.ofSubsetMap_comp _ _ _ _ h₂, ← TopPair.ofSubsetMap_id (fun _ hx ↦ hx)]
  refine TopPair.ofSubsetHomotopy (sigmaRadialHomotopy ι n).symm fun t p (hp : _ < _) ↦ ?_
  -- As above, restate the goal on the deformation itself.
  change 2⁻¹ < ‖((sigmaRadialHomotopy ι n (σ t, p)).2 : Fin n → ℝ)‖
  exact hp.trans_le (norm_le_norm_sigmaRadialHomotopy ι n _ p)

/-- The inclusion of the open balls into the disks, as a map of pairs
`∐ᵢ (open ball, open shell) ⟶ ∐ᵢ (Dⁿ, open shell)`. -/
private def sigmaBallOpenShellPairToOpenShellPair :
    sigmaBallOpenShellPair ι n ⟶ sigmaOpenShellDiskPair ι n :=
  TopPair.ofHom (TopCat.ofHom ⟨Sigma.map id fun _ ↦ inclusion ball_subset_closedBall,
      continuous_sigma_map.2 fun _ ↦ continuous_inclusion ball_subset_closedBall⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨Sigma.map id (fun _ ↦ inclusion ball_subset_closedBall) p.val,
        p.property⟩,
      (continuous_sigma_map.2 fun _ ↦ continuous_inclusion ball_subset_closedBall).comp
        continuous_subtypeVal |>.subtype_mk _⟩)
    rfl

/-- The open balls fill the disks of `∐ᵢ Dⁿ` outside the boundary spheres. -/
private lemma range_fst_sigmaBallOpenShellPairToOpenShellPair :
    Set.range (TopPair.Hom.fst (sigmaBallOpenShellPairToOpenShellPair ι n)) =
      {p | ‖(p.2 : Fin n → ℝ)‖ < 1} := by
  ext ⟨i, y⟩
  refine ⟨?_, fun (hy : ‖(y : Fin n → ℝ)‖ < 1) ↦ ⟨⟨i, y, mem_ball_zero_iff.2 hy⟩, rfl⟩⟩
  rintro ⟨⟨j, z⟩, h⟩
  have h' : (⟨j, inclusion ball_subset_closedBall z⟩ :
      Σ _ : ι, closedBall (0 : Fin n → ℝ) 1) = ⟨i, y⟩ := h
  obtain ⟨rfl, hzy⟩ := Sigma.mk.inj_iff.1 h'
  rw [← eq_of_heq hzy]
  exact mem_ball_zero_iff.1 z.property

/-- **Excision of the boundary spheres** from `∐ᵢ (Dⁿ, open shell)`, with values in a local
system. -/
private lemma quasiIso_directCochainComplexMap_sigmaBallOpenShellPairToOpenShellPair
    (L : LocalCoefficientSystem.{u, w, max u w v} R (sigmaOpenShellDiskPair ι n).fst) :
    QuasiIso (TopPair.directCochainComplexMap
      (sigmaBallOpenShellPairToOpenShellPair ι n) L) := by
  refine TopPair.quasiIso_directCochainComplexMap_of_isOpen.{u, w, v} L ?_ ?_ ?_ ?_ ?_
  · -- The first component is `Sigma.map id (inclusion _)` by definition; restating the goal
    -- exposes the `Sigma.map` form that `isEmbedding_sigmaMap` matches.
    change IsEmbedding (@Sigma.map ι ι (fun _ ↦ ball (0 : Fin n → ℝ) 1)
      (fun _ ↦ closedBall (0 : Fin n → ℝ) 1) id fun _ ↦ inclusion ball_subset_closedBall)
    rw [isEmbedding_sigmaMap Function.injective_id]
    exact fun _ ↦ IsEmbedding.inclusion _
  · rintro ⟨i, y⟩ ⟨⟨q, hqS⟩, hq⟩
    have hq' : q = ⟨i, inclusion ball_subset_closedBall y⟩ := hq
    have h : (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖ := by
      rw [hq'] at hqS
      exact hqS
    exact ⟨⟨⟨i, y⟩, h⟩, rfl⟩
  · rw [range_fst_sigmaBallOpenShellPairToOpenShellPair]
    exact isOpen_lt (continuous_norm_sigma_snd ι n) continuous_const
  · rw [TopPair.range_ofSubset_map]
    exact isOpen_lt continuous_const (continuous_norm_sigma_snd ι n)
  · rw [range_fst_sigmaBallOpenShellPairToOpenShellPair, TopPair.range_ofSubset_map]
    refine eq_univ_of_forall fun (p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1) ↦ ?_
    rcases lt_or_ge ‖(p.2 : Fin n → ℝ)‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr (show 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖ by linarith)

end DiskPair

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The characteristic maps, as a map of pairs from the disks relative to their open shells to the
`n`-skeleton relative to `TauCeti.skeletonOpenNeighborhood C n`. -/
private def sigmaOpenShellPairToOpenNeighborhoodPair (n : ℕ) :
    sigmaOpenShellDiskPair (cell C n) n ⟶ skeletonOpenNeighborhoodPair C n :=
  TopPair.ofHom (TopCat.ofHom (sigmaCharacteristicMap C n))
    (TopCat.ofHom ⟨fun p ↦ ⟨map n p.val.1 p.val.2, (map_mem_skeletonOpenNeighborhood_iff p.val.1
      (mem_closedBall_zero_iff.1 p.val.2.property)).2 p.property⟩,
      (continuous_subtypeVal.comp ((sigmaCharacteristicMap C n).continuous.comp
        continuous_subtypeVal)).subtype_mk _⟩)
    rfl

/-- On the open balls the characteristic maps have image the union of the open `n`-cells, the
complement of `Xⁿ⁻¹` in `Xⁿ`. -/
private lemma range_fst_sigmaBallOpenShellPairToOpenNeighborhoodPair (n : ℕ) :
    Set.range (TopPair.Hom.fst (sigmaBallOpenShellPairToOpenShellPair (cell C n) n ≫
        sigmaOpenShellPairToOpenNeighborhoodPair C n)) =
      (Subtype.val ⁻¹' (skeletonLT C n : Set X))ᶜ := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨⟨j, y⟩, rfl⟩
    exact map_notMem_skeletonLT j (mem_ball_zero_iff.1 y.property)
  · obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.1 x.property
    · exact (hx hx').elim
    · exact ⟨⟨j, y, mem_ball_zero_iff.2 hy⟩, Subtype.ext hxy⟩

/-- **Excision of `Xⁿ⁻¹`** from `(Xⁿ, TauCeti.skeletonOpenNeighborhood C n)`, read through the
characteristic maps of the open `n`-cells, with values in a local system. -/
private lemma quasiIso_directCochainComplexMap_sigmaBallOpenShellPairToOpenNeighborhoodPair
    (n : ℕ)
    (L : LocalCoefficientSystem.{u, w, max u w v} R (skeletonOpenNeighborhoodPair C n).fst) :
    QuasiIso (TopPair.directCochainComplexMap
      (sigmaBallOpenShellPairToOpenShellPair (cell C n) n ≫
        sigmaOpenShellPairToOpenNeighborhoodPair C n) L) := by
  have hsub : (⋃ j : cell C n, openCell (C := C) n j) ⊆
      (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
    rw [← skeletonLT_succ_diff_skeletonLT n]
    exact sdiff_subset
  refine TopPair.quasiIso_directCochainComplexMap_of_isOpen.{u, w, v} L ?_ ?_ ?_ ?_ ?_
  · -- On the open balls the characteristic maps are a homeomorphism onto the open `n`-cells.
    have h : ⇑(ConcreteCategory.hom (TopPair.Hom.fst
        (sigmaBallOpenShellPairToOpenShellPair (cell C n) n ≫
          sigmaOpenShellPairToOpenNeighborhoodPair C n))) =
        inclusion hsub ∘ iUnionOpenCellHomeomorph (C := C) n := by
      funext p
      exact Subtype.ext (iUnionOpenCellHomeomorph_apply n p).symm
    rw [h]
    exact (IsEmbedding.inclusion hsub).comp (iUnionOpenCellHomeomorph (C := C) n).isEmbedding
  · rintro ⟨j, y⟩ hy
    rw [TopPair.range_ofInclusion_map] at hy
    have hy' : map n j y ∈ skeletonOpenNeighborhood C n := hy
    rw [map_mem_skeletonOpenNeighborhood_iff j (mem_ball_zero_iff.1 y.property).le] at hy'
    exact ⟨⟨⟨j, y⟩, hy'⟩, rfl⟩
  · rw [range_fst_sigmaBallOpenShellPairToOpenNeighborhoodPair]
    exact ((skeletonLT C n).closed.preimage continuous_subtypeVal).isOpen_compl
  · rw [TopPair.range_ofInclusion_map]
    exact isOpen_skeletonOpenNeighborhood C n
  · rw [range_fst_sigmaBallOpenShellPairToOpenNeighborhoodPair, TopPair.range_ofInclusion_map]
    refine eq_univ_of_forall fun (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) ↦ ?_
    by_cases hx : (x : X) ∈ (skeletonLT C n : Set X)
    · exact Or.inr (skeletonLT_subset_skeletonOpenNeighborhood n hx)
    · exact Or.inl hx

/-- The square of pairs comparing the characteristic maps with their versions on the open
thickenings. -/
private lemma characteristicPairMap_comp_skeletonPairToOpenNeighborhood (n : ℕ) :
    characteristicPairMap C n ≫ skeletonPairToOpenNeighborhood C n =
      sigmaDiskPairToOpenShellPair (cell C n) n ≫ sigmaOpenShellPairToOpenNeighborhoodPair C n := by
  ext x : 2
  · obtain ⟨⟨j, y⟩, hy⟩ := x
    have ha : (TopPair.Hom.snd (sigmaDiskPairToOpenShellPair (cell C n) n) ⟨⟨j, y⟩, hy⟩).val =
        ⟨j, y⟩ :=
      TopPair.ofSubsetMap_snd_apply _ _ _
    exact Subtype.ext ((skeletonPairToOpenNeighborhood_snd_apply C n _).trans (congrArg
      (fun p : Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1 ↦ map n p.1 p.2) ha.symm))
  · exact (skeletonPairToOpenNeighborhood_fst_apply C n _).trans (congrArg
      (TopPair.Hom.fst (sigmaOpenShellPairToOpenNeighborhoodPair C n))
      (TopPair.ofSubsetMap_fst_apply _ (mapsTo_sphere_openShell (cell C n) n) x)).symm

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
      (sigmaOpenShellPairToOpenNeighborhoodPair C n) L') := by
    have h :=
      quasiIso_directCochainComplexMap_sigmaBallOpenShellPairToOpenNeighborhoodPair.{w, v, u} C n L'
    have := quasiIso_directCochainComplexMap_sigmaBallOpenShellPairToOpenShellPair.{w, v, u}
      (cell C n) n ((LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (sigmaOpenShellPairToOpenNeighborhoodPair C n)).hom).obj L')
    rw [TopPair.directCochainComplexMap_comp] at h
    exact (quasiIso_iff_comp_right _ _).1 h
  -- The thickenings of the disk pairs and of the skeletal pair are homotopy equivalences.
  have hj : QuasiIso (TopPair.directCochainComplexMap
      (sigmaDiskPairToOpenShellPair (cell C n) n) ((LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (sigmaOpenShellPairToOpenNeighborhoodPair C n)).hom).obj L')) :=
    ⟨fun k ↦ (quasiIsoAt_iff_isIso_homologyMap _ k).2
      (TopPair.isIso_directCohomologyMap_of_homotopyInverse.{u, w, max u v} _ _
        (sigmaOpenShellPairToDiskPair (cell C n) n)
        ⟨sigmaDiskPairToOpenShellPairHomotopy (cell C n) n⟩
        ⟨sigmaOpenShellPairToDiskPairHomotopy (cell C n) n⟩ k)⟩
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
  -- The thickening of the skeletal pair is the identity of `Xⁿ`, so the system it pulls `L` back
  -- to is `L`, up to the canonical isomorphism, which the cochain maps are natural in.
  have hid : (TopPair.Hom.fst (skeletonPairToOpenNeighborhood C n)).hom = ContinuousMap.id _ :=
    ContinuousMap.ext (skeletonPairToOpenNeighborhood_fst_apply C n)
  let η : (LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (skeletonPairToOpenNeighborhood C n)).hom).obj L' ≅ L :=
    eqToIso (congrArg (fun g ↦ (LocalCoefficientSystem.pullback g).obj L') hid) ≪≫
      (pullbackIdIso _).app L
  rw [← quasiIso_iff_comp_left ((skeletonPair C n).directCochainComplexCoefficientMap η.hom),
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
