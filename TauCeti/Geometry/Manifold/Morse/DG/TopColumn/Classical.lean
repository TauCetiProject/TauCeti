/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Cohomology
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.TopDegree
import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Duality

/-!
# The component at the maximum with coefficients in a classical local system

Let `f` be a Morse function on a compact manifold `M` of dimension `n` with a single critical point
`x_max` of index `n`, and let `L` be a local system on the space `Y` whose Moore loops at `y₀` carry
the Barraud–Cornea cocycle, read as a DG local system concentrated in degree zero. In the top degree
`-n` a chain of the DG Morse complex is supported at `x_max`, so it is an element `a` of the fibre
`L(y₀)`, and it is a cycle exactly when the entries of the cocycle out of `x_max` kill `a`. Hence
the component at the maximum (`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`) identifies the
top homology with the common kernel of these entries.

The same is proved for the opposite function `-f` and the backward chain system twisted by a local
system `K'` of rank one, with coefficients in `L ⊗ K` for `K * K' = 1`. The two twists cancel, and
the entries which matter are those of the cocycle of `f` into its minimum, with the loops reversed.
For `K = K'` the orientation local system this is the top homology of a manifold which need not be
orientable, with coefficients in `L ⊗ o`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_dgMorseMaxComponent_classical_eq_iff`: the elements of the fibre which are components at
  the maximum are those killed by the entries of the cocycle out of it.
* `exists_linearEquiv_homology_dgMorseComplex_classical`: the component at the maximum identifies
  the top homology with their submodule.
* `injective_dgMorseMaxComponent_negMorseRankOneTwist`,
  `exists_dgMorseMaxComponent_negMorseRankOneTwist_eq_iff`,
  `exists_linearEquiv_homology_dgMorseComplex_negMorseRankOneTwist`: the versions for `-f` with
  coefficients in the inverse twist.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Proposition 2.5).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5, 9 and 12.
-/

public section

open CategoryTheory Set HomologicalComplex Module MulOpposite
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- An injective linear map `C` into a module `N` identified with `F`, whose image is the submodule
`P` of `F`, is a linear equivalence onto `P`. -/
private theorem exists_linearEquiv_submodule_of_forall_exists_iff {R H F N : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup F] [Module R F] [AddCommGroup N] [Module R N]
    (C : H →ₗ[R] N) (hC : Function.Injective C) (ε : F ≃ₗ[R] N) (P : Submodule R F)
    (h : ∀ a, (∃ α, C α = ε a) ↔ a ∈ P) :
    ∃ Φ : H ≃ₗ[R] P, ∀ α, C α = ε (Φ α) := by
  have hmem (α : H) : ε.symm (C α) ∈ P := (h _).1 ⟨α, (ε.apply_symm_apply _).symm⟩
  refine ⟨LinearEquiv.ofBijective ((ε.symm.toLinearMap ∘ₗ C).codRestrict P hmem)
    ⟨fun α β hαβ ↦ hC (ε.symm.injective (congrArg Subtype.val hαβ)), fun ⟨a, ha⟩ ↦ ?_⟩,
    fun α ↦ (ε.apply_symm_apply _).symm⟩
  obtain ⟨α, hα⟩ := (h a).2 ha
  exact ⟨α, Subtype.ext ((ε.symm_apply_eq).2 hα)⟩

section Forward

variable (L : LocalCoefficientSystem.{u, u, w} R Y) {xmax : criticalPoints 𝓘(ℝ, E) f}
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f xmax = finrank ℝ E)

/-- A chain of degree `-n` is supported at the only maximum, so it is a cycle exactly when the
entries of the cocycle out of the maximum kill its value there. -/
private theorem dgMorseComplex_d_eq_zero_iff_classical
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    {k : ℤ} (hk : k + finrank ℝ E = 0)
    (g : (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).X k) :
    ((hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).d k (k + 1)).hom g = 0 ↔
      ∀ y, classicalAction L (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m xmax y))
        ((twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L) k g :
            criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) xmax) = 0 := by
  refine (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl g).trans
    (funext_iff.trans (forall_congr' fun y ↦ ?_))
  -- The complex in which `g` lives depends on the differential of the fibre, so the motive of a
  -- rewrite with `classicalDGLocalSystem_differential` is not type-correct, and the lemmas are
  -- applied as terms.
  refine Eq.congr_left ((twistedDifferential_apply _ _ _ _).trans ((congrArg₂ (· + ·)
    (LinearMap.congr_fun (classicalDGLocalSystem_differential _) _)
    (Finset.sum_eq_single xmax (fun p _ hp ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim))).trans
      ((zero_add _).trans ?_)))
  · -- Away from the maximum the value has degree `ind p - n ≠ 0` in the trivial grading.
    have hp0 := ((mem_trivialGrading_iff R _).1 (mem_twistedTotalGrading_iff.1
      (twistedCochainComplexXEquiv _ _ (isDGRightModule_fiber L) k g).property p)).resolve_left
        fun h ↦ hp (huniq p (by omega))
    exact (congrArg _ ((congrArg _ hp0).trans (map_zero _))).trans (smul_zero _)
  · -- The value at the maximum has degree zero, so its Koszul sign is `1`.
    refine congrArg _ ((koszulTwist_one_eq_negOnePow_smul (q := 0)
      ((mem_trivialGrading_iff R _).2 (Or.inl rfl))).trans ?_)
    rw [Int.negOnePow_zero, one_smul]
    rfl

/-- **The elements of the fibre which occur at a unique maximum.** Let `L` be a local system on `Y`,
read at `y₀` as a DG local system concentrated in degree zero, and `x_max` the only critical point
of index `n`, the dimension of `M`. An element `a` of the fibre `L(y₀)` is the component at `x_max`
of a class of the top degree `k = -n` exactly when every entry of the Barraud–Cornea cocycle out of
`x_max` kills `a`: the chain `a ⊗ x_max` is then a cycle. -/
theorem exists_dgMorseMaxComponent_classical_eq_iff
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    {k : ℤ} (hk : k + finrank ℝ E = 0) (a : L.obj (FundamentalGroupoid.mk y₀)) :
    (∃ α, (hX.dgMorseMaxComponent hf hdense hθ hc S (classicalDGLocalSystem y₀ L) hmax k α :
        (classicalDGLocalSystem y₀ L).isDGRightModule.Cohomology) =
          classicalDGLocalSystemCohomologyEquiv y₀ L a) ↔
      ∀ y, classicalAction L (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m xmax y)) a = 0 := by
  classical
  obtain rfl : k = -(finrank ℝ E : ℤ) := by omega
  set e := twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
    (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber L)
      (-(finrank ℝ E : ℤ))
  have hcycle := hX.dgMorseComplex_d_eq_zero_iff_classical hf hdense hθ hc S L huniq hk
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨g, hg, rfl⟩ := (hX.dgMorseComplex hf hdense hθ hc S
      (classicalDGLocalSystem y₀ L)).exists_homologyπ_moduleCatCyclesMk_eq
        (-(finrank ℝ E : ℤ) + 1) (by simp) α
    have hga : (e g : criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) xmax = a := by
      refine (classicalDGLocalSystemCohomologyEquiv y₀ L).injective (Eq.trans ?_ hα)
      rw [classicalDGLocalSystemCohomologyEquiv_apply]
      exact (coe_dgMorseMaxComponent_homologyπ hX hf hdense hθ hc S _ hmax g hg).symm
    exact hga ▸ (hcycle g).1 hg
  · intro ha
    have hz : Pi.single xmax a ∈ twistedTotalGrading
        (trivialGrading R (L.obj (FundamentalGroupoid.mk y₀)))
        (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
        (-(finrank ℝ E : ℤ)) := by
      refine mem_twistedTotalGrading_iff.2 fun p ↦ (mem_trivialGrading_iff R _).2 ?_
      by_cases hp : p = xmax
      · subst hp
        left
        omega
      · exact Or.inr (Pi.single_eq_of_ne hp _)
    have hval : (e (e.symm ⟨_, hz⟩) :
        criticalPoints 𝓘(ℝ, E) f → L.obj (FundamentalGroupoid.mk y₀)) xmax = a :=
      (congrFun (congrArg Subtype.val (e.apply_symm_apply ⟨_, hz⟩)) xmax).trans
        (Pi.single_eq_same _ _)
    have hg := (hcycle (e.symm ⟨_, hz⟩)).2 (hval.symm ▸ ha)
    refine ⟨(hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).homologyπ _
      ((hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).moduleCatCyclesMk _ _
        (by simp) hg), ?_⟩
    rw [classicalDGLocalSystemCohomologyEquiv_apply]
    refine (coe_dgMorseMaxComponent_homologyπ hX hf hdense hθ hc S _ hmax _ hg).trans ?_
    congr 1
    exact Subtype.ext hval

/-- **The top homology with classical coefficients is the common kernel of the entries out of the
maximum.** Let `L` be a local system on `Y`, read at `y₀` as a DG local system concentrated in
degree zero, and `x_max` the only critical point of index `n`, the dimension of `M`. The component
at `x_max` identifies the homology of the top degree `k = -n` with the submodule of the fibre
`L(y₀)` killed by every entry of the Barraud–Cornea cocycle out of `x_max`. -/
theorem exists_linearEquiv_homology_dgMorseComplex_classical
    (huniq : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E →
      x = xmax)
    {k : ℤ} (hk : k + finrank ℝ E = 0) :
    ∃ Φ : (hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).homology k ≃ₗ[R]
        (⨅ y, LinearMap.ker (classicalAction L
          (op ((hX.barraudCorneaCocycle hf hdense hθ hc S).m xmax y))) :
            Submodule R (L.obj (FundamentalGroupoid.mk y₀))),
      ∀ α, (hX.dgMorseMaxComponent hf hdense hθ hc S (classicalDGLocalSystem y₀ L) hmax k α :
          (classicalDGLocalSystem y₀ L).isDGRightModule.Cohomology) =
        classicalDGLocalSystemCohomologyEquiv y₀ L (Φ α) :=
  exists_linearEquiv_submodule_of_forall_exists_iff
    (((classicalDGLocalSystem y₀ L).isDGRightModule.cohomologyGrading
      (k + finrank ℝ E)).subtype ∘ₗ
        hX.dgMorseMaxComponent hf hdense hθ hc S (classicalDGLocalSystem y₀ L) hmax k)
    (Subtype.val_injective.comp
      (hX.injective_dgMorseMaxComponent_classical hf hdense hθ hc S L hmax huniq hk))
    (classicalDGLocalSystemCohomologyEquiv y₀ L) _ fun a ↦
      (hX.exists_dgMorseMaxComponent_classical_eq_iff hf hdense hθ hc S L hmax huniq hk a).trans
        (by simp only [Submodule.mem_iInf, LinearMap.mem_ker])

end Forward

section Backward

variable [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
  (L : LocalCoefficientSystem.{u, u, w} R Y) {zmax : criticalPoints 𝓘(ℝ, E) (-f)}
  (hzmax : manifoldMorseIndex 𝓘(ℝ, E) (-f) zmax = finrank ℝ E)
  (huniq : ∀ z : criticalPoints 𝓘(ℝ, E) (-f),
    manifoldMorseIndex 𝓘(ℝ, E) (-f) z = finrank ℝ E → z = zmax)
  {K K' : RankOneLocalSystem Y y₀ R} (hK : K * K' = 1)

include huniq hK in
/-- **With classical coefficients in the inverse twist the component at a unique maximum of `-f` is
injective in the top degree.** Let `K * K' = 1`, and let `z_max` be the only critical point of top
index of `-f`. For the backward chain system of `S` twisted by `K'` and coefficients in `L ⊗ K`, for
a local system `L` read at `y₀`, a class of degree `-n` with zero component at `z_max` is zero. -/
theorem injective_dgMorseMaxComponent_negMorseRankOneTwist {k : ℤ} (hk : k + finrank ℝ E = 0) :
    Function.Injective ((hX.neg hf).dgMorseMaxComponent hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseRankOneTwist hf hdense hθ hc K' S)
        (K.tensor.obj (classicalDGLocalSystem y₀ L)) hzmax k) :=
  ((hX.neg hf).injective_dgMorseMaxComponent_rankOneTwist_tensor_iff hf.neg _ _ _ _ K' _ hzmax hK
    k).2 ((hX.neg hf).injective_dgMorseMaxComponent_classical hf.neg _ _ _ _ L hzmax huniq hk)

include huniq hK in
/-- **The elements of the fibre which occur at a unique maximum of `-f`, with coefficients in the
inverse twist.** Let `K * K' = 1`, and let `z_max` be the only critical point of top index of `-f`.
For the backward chain system of `S` twisted by `K'` and coefficients in `L ⊗ K`, for a local system
`L` read at `y₀`, an element `a` of the fibre `L(y₀)` is the component at `z_max` of a class of
degree `-n` exactly when the reversals of all entries of the Barraud–Cornea cocycle of `f` into the
minimum `z_max` kill `a`. -/
theorem exists_dgMorseMaxComponent_negMorseRankOneTwist_eq_iff {k : ℤ} (hk : k + finrank ℝ E = 0)
    (a : L.obj (FundamentalGroupoid.mk y₀)) :
    (∃ α, DGRightModuleCat.restrictScalarsCohomologyEquiv K.twist (classicalDGLocalSystem y₀ L)
        ((hX.neg hf).dgMorseMaxComponent hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseRankOneTwist hf hdense hθ hc K' S)
          (K.tensor.obj (classicalDGLocalSystem y₀ L)) hzmax k α) =
        classicalDGLocalSystemCohomologyEquiv y₀ L a) ↔
      ∀ y : criticalPoints 𝓘(ℝ, E) f, classicalAction L (op (GradedOpposite.unop
        (cubicalChainInternalGrading (MooreLoopSpace Y y₀) R) (loopChainReversal Y y₀ R
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).m y
            (Set.equivOfEq criticalPoints_neg zmax))))) a = 0 := by
  refine ((hX.neg hf).exists_dgMorseMaxComponent_rankOneTwist_tensor_eq_iff hf.neg _ _ _ _ K' _
    hzmax hK k _).trans (((hX.neg hf).exists_dgMorseMaxComponent_classical_eq_iff hf.neg _ _ _ _ L
      hzmax huniq hk a).trans ?_)
  refine ((Set.equivOfEq criticalPoints_neg).forall_congr fun y ↦ ?_)
  rw [hX.barraudCorneaCocycle_negMorseTwistingChainSystem_m hf hdense hθ hc S,
    barraudCorneaCochainCocycle_m, MulOpposite.op_neg, map_neg, LinearMap.neg_apply, neg_eq_zero]
  -- The sign of the entry of the cochain cocycle does not matter.
  rcases Int.units_eq_one_or (InternalGrading.quadraticExponent
    ((manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg y) : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg zmax))).negOnePow with hs | hs
  · rw [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, MulOpposite.op_neg, map_neg, LinearMap.neg_apply, neg_eq_zero]

include huniq hK in
/-- **The top homology for `-f` with classical coefficients in the inverse twist.** Let
`K * K' = 1`, and let `z_max` be the only critical point of top index of `-f`. For the backward
chain system of `S` twisted by `K'` and coefficients in `L ⊗ K`, for a local system `L` read at
`y₀`, the component at `z_max` identifies the homology of degree `-n` with the submodule of the
fibre `L(y₀)` killed by the reversals of all entries of the Barraud–Cornea cocycle of `f` into the
minimum `z_max`. -/
theorem exists_linearEquiv_homology_dgMorseComplex_negMorseRankOneTwist {k : ℤ}
    (hk : k + finrank ℝ E = 0) :
    ∃ Φ : ((hX.neg hf).dgMorseComplex hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseRankOneTwist hf hdense hθ hc K' S)
          (K.tensor.obj (classicalDGLocalSystem y₀ L))).homology k ≃ₗ[R]
        (⨅ y : criticalPoints 𝓘(ℝ, E) f, LinearMap.ker (classicalAction L (op (GradedOpposite.unop
          (cubicalChainInternalGrading (MooreLoopSpace Y y₀) R) (loopChainReversal Y y₀ R
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).m y
              (Set.equivOfEq criticalPoints_neg zmax)))))) :
          Submodule R (L.obj (FundamentalGroupoid.mk y₀))),
      ∀ α, DGRightModuleCat.restrictScalarsCohomologyEquiv K.twist (classicalDGLocalSystem y₀ L)
          ((hX.neg hf).dgMorseMaxComponent hf.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc)
            (hX.negMorseRankOneTwist hf hdense hθ hc K' S)
            (K.tensor.obj (classicalDGLocalSystem y₀ L)) hzmax k α) =
        classicalDGLocalSystemCohomologyEquiv y₀ L (Φ α) :=
  exists_linearEquiv_submodule_of_forall_exists_iff
    ((DGRightModuleCat.restrictScalarsCohomologyEquiv K.twist
      (classicalDGLocalSystem y₀ L)).toLinearMap ∘ₗ
        ((K.tensor.obj (classicalDGLocalSystem y₀ L)).isDGRightModule.cohomologyGrading
          (k + finrank ℝ E)).subtype ∘ₗ (hX.neg hf).dgMorseMaxComponent hf.neg _ _ _ _ _ hzmax k)
    ((LinearEquiv.injective _).comp (Subtype.val_injective.comp
      (hX.injective_dgMorseMaxComponent_negMorseRankOneTwist hf hdense hθ hc S L hzmax huniq hK
        hk)))
    (classicalDGLocalSystemCohomologyEquiv y₀ L) _ fun a ↦
      (hX.exists_dgMorseMaxComponent_negMorseRankOneTwist_eq_iff hf hdense hθ hc S L hzmax huniq hK
        hk a).trans (by simp only [Submodule.mem_iInf, LinearMap.mem_ker])

end Backward

end IsAdaptedPseudoGradient

end TauCeti
