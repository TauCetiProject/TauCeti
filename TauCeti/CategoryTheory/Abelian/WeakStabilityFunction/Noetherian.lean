/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.HNFiltration
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.SerreClass.Noetherian
import TauCeti.CategoryTheory.ObjectProperty.Subobject
import Mathlib.Algebra.Homology.ShortComplex.Pullback

/-!
# Harder–Narasimhan filtrations of Noetherian objects for a weak stability function

Let `W` be a weak stability function on an abelian category `C`. A Noetherian object has a
Harder–Narasimhan filtration as soon as the imaginary parts of the central charges of its subobjects
form a well-founded set of real numbers. This condition holds for every object when `Im Z` has
discrete image in `ℝ`. So `W` has the Harder–Narasimhan property when every object is Noetherian and
`Im Z` has discrete image (Macrì–Schmidt, Remark 4.14, which extends their Proposition 4.10 to weak
stability functions). There is no condition on `Re Z`.

The Noetherian hypothesis cannot be replaced by the chain conditions on slopes that suffice for a
stability function (`CategoryTheory.StabilityFunction.hasHNProperty_of_wellFounded`). A
counterexample is
`TauCeti.Examples.WeakStabilityFunction.isEmpty_hnFiltration_rankOp_polynomialModule`.

## Main results

* `CategoryTheory.WeakStabilityFunction.nonempty_hnFiltration_of_isNoetherianObject_of_isWF`: a
  Noetherian object whose subobjects have a well-founded set of imaginary parts of central charges
  has a Harder–Narasimhan filtration.
* `CategoryTheory.WeakStabilityFunction.hasHNProperty_of_isNoetherianObject_of_isWF`: if this holds
  for every object, `W` has the Harder–Narasimhan property.
* `CategoryTheory.WeakStabilityFunction.isWF_range_im_of_discreteTopology`: if the image of `Im Z`
  is discrete in `ℝ`, the imaginary parts of the central charges of objects form a well-founded set.
* `CategoryTheory.WeakStabilityFunction.hasHNProperty_of_isNoetherianObject_of_discreteTopology`: if
  every object is Noetherian and the image of `Im Z` is discrete in `ℝ`, then `W` has the
  Harder–Narasimhan property.

## Implementation notes

Macrì and Schmidt read the filtration off the convex hull of the central charges of the subobjects.
Here the filtration is built from its first step, by Noetherian induction
(`CategoryTheory.isNoetherianObject_induction`): the filtration of `X` is the first step `M`
followed by the filtration of `X / M` (`CategoryTheory.Abelian.HNFiltration.ofShortExact`).

For a slope `ν`, the objects all of whose quotients have slope at least `ν` are closed under
quotients and extensions, so a Noetherian object has a greatest subobject `T_ν` of this kind. Among
the nonzero `T_ν`, one of least imaginary part has the largest slope `m` of a nonzero subobject, and
the first step is `M = T_m`. It is semistable, and it contains every subobject of slope `m`. The
slope `⊤` needs no separate treatment: for `m = ⊤`, the first step is the largest subobject with
`Im Z = 0`.

## References

* Emanuele Macrì and Benjamin Schmidt, *Lectures on Bridgeland stability*, in *Moduli of curves*,
  Lect. Notes Unione Mat. Ital. 21 (2017), Lemma 4.9, Proposition 4.10, Exercise 4.11 and
  Remark 4.14.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, files `MaximalDestabilizing.lean`, `StrictDrop.lean` and `Existence.lean` of the
  folder `DerivedAlgGeo/AlgebraicGeometry/Stability/Slope/HarderNarasimhan/` (MIT licence). They
  prove existence for the slope of coherent sheaves in the same steps: a largest slope
  (`exists_slopeMax`), a maximal destabilising subobject (`exists_maximalDestabilizing`,
  `maximalDestabilizing_isSemistable`), smaller slopes in the quotient by it
  (`topSlope_lt_of_maximalDestabilizing`), and the filtration of the quotient joined to it
  (`exists_filtration`). There the largest slope comes from slopes bounded above with bounded
  denominators, in place of the subobjects `T_ν`, and the recursion is on the multiplicity, in place
  of Noetherian induction.
-/

public section

open TauCeti

namespace CategoryTheory

open Limits

universe w v u

namespace WeakStabilityFunction

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (W : WeakStabilityFunction C)

/-! ### Objects whose quotients have slope at least `ν` -/

/-- The class of the objects all of whose quotients have slope at least `ν`. -/
private def quotientsGE (ν : WithTop ℝ) : ObjectProperty C :=
  fun X ↦ ∀ ⦃Q : C⦄ (p : X ⟶ Q) [Epi p], ν ≤ W.slope Q

section QuotientsGE

variable {W} {ν : WithTop ℝ}

private lemma quotientsGE.le_slope {X : C} (h : quotientsGE W ν X) : ν ≤ W.slope X :=
  h (𝟙 X)

private instance : (quotientsGE W ν).ContainsZero where
  exists_zero := ⟨_, isZero_zero C, fun Q p _ ↦ by
    rw [W.slope_eq_top_of_isZero (.of_epi p (isZero_zero C))]
    exact le_top⟩

private instance : (quotientsGE W ν).IsClosedUnderQuotients where
  prop_of_epi p _ h _ q _ := h (p ≫ q)

private instance : (quotientsGE W ν).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ Q p _ := by
    -- A quotient `Q` of `S.X₂` is an extension of a quotient of `S.X₃` by the image of `S.X₁`.
    have := hS.epi_g
    let q : S.X₃ ⟶ cokernel (S.f ≫ p) := hS.exact.desc (p ≫ cokernel.π _) (by
      rw [← Category.assoc, cokernel.condition])
    have : Epi q := epi_of_epi_fac (hS.exact.g_desc _ _)
    exact (le_min (h₁ (factorThruImage (S.f ≫ p))) (h₃ q)).trans
      (min_slope_X₁_slope_X₃_le_slope_X₂ (ShortComplex.shortExact_image_ι_cokernel_π (S.f ≫ p)))

private instance : (quotientsGE W ν).IsClosedUnderBinaryCoproducts :=
  ObjectProperty.isClosedUnderBinaryCoproducts_of_isClosedUnderExtensions _

end QuotientsGE

/-- If a quotient `Q` of `X` has slope less than that of `X`, the kernel of `X ⟶ Q` is nonzero, of
slope greater than that of `X`. -/
private lemma slope_lt_slope_kernel {X Q : C} (p : X ⟶ Q) [Epi p] (h : W.slope Q < W.slope X) :
    ¬ IsZero (kernel p) ∧ W.slope X < W.slope (kernel p) :=
  -- This is `ShortComplex.kernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact := kernelSequence_shortExact p
  ⟨fun hK ↦ h.ne' (slope_X₂_eq_slope_X₃_of_centralCharge_X₁_eq_zero hS
    (W.zeroCharge_def.1 (W.zeroCharge.prop_of_isZero hK))), slope_X₂_lt_slope_X₁_of_lt hS h⟩

/-! ### Maximal destabilising subobjects -/

variable {W} {E : C}

/-- If the imaginary parts of the central charges of the subobjects of `E` form a well-founded set,
so do those of the subobjects of a quotient of `E`. -/
private lemma isWF_range_im_of_epi {Z : AbelianK0 C →+ ℂ} {X : C} (p : E ⟶ X) [Epi p]
    (hZ : (Set.range fun A : Subobject E ↦ (Z (AbelianK0.of (A : C))).im).IsWF) :
    (Set.range fun A : Subobject X ↦ (Z (AbelianK0.of (A : C))).im).IsWF := by
  -- This is `ShortComplex.kernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact := kernelSequence_shortExact p
  -- The preimage in `E` of `A` is an extension of `A` by the kernel of `p`.
  have key (A : Subobject X) : (Z (AbelianK0.of (Subobject.mk (pullback.snd A.arrow p) : C))).im =
      (Z (AbelianK0.of (kernel p))).im + (Z (AbelianK0.of (A : C))).im := by
    rw [AbelianK0.of_congr (Subobject.underlyingIso _)]
    simpa using congrArg Complex.im (AbelianK0.map_of_shortExact Z (hS.pull A.arrow))
  rw [Set.isWF_iff_no_descending_seq] at hZ ⊢
  intro f hf hmem
  choose A hA using hmem
  exact hZ _ (hf.const_add (Z (AbelianK0.of (kernel p))).im) fun n ↦
    ⟨Subobject.mk (pullback.snd (A n).arrow p), (key (A n)).trans (congrArg _ (hA n))⟩

/-- If `E` has a nonzero subobject of slope at least `ν`, it has one all of whose quotients have
slope at least `ν`. -/
private lemma exists_quotientsGE
    (hW : (Set.range fun A : Subobject E ↦ (W.centralCharge (AbelianK0.of (A : C))).im).IsWF)
    {ν : WithTop ℝ} {L : Subobject E} (hL : ¬ IsZero (L : C)) (hν : ν ≤ W.slope (L : C)) :
    ∃ T : Subobject E, ¬ IsZero (T : C) ∧ quotientsGE W ν (T : C) := by
  obtain ⟨T, hTm⟩ := Set.IsPWO.exists_minimalFor
    (fun A : Subobject E ↦ (W.centralCharge (AbelianK0.of (A : C))).im)
    {T | ¬ IsZero (T : C) ∧ ν ≤ W.slope (T : C)}
    (hW.mono (Set.image_subset_range _ _)).isPWO ⟨L, hL, hν⟩
  obtain ⟨hT, hνT⟩ := hTm.prop
  refine ⟨T, hT, fun Q p _ ↦ not_lt.1 fun hlt ↦ ?_⟩
  -- The kernel `K` of a quotient `Q` of slope less than `ν` is nonzero of slope greater than `ν`,
  -- so `Im Z(T) ≤ Im Z(K)`, and `Q` has slope `⊤`.
  obtain ⟨hK, hTK⟩ := slope_lt_slope_kernel W p (hlt.trans_le hνT)
  let e := Subobject.underlyingIso (kernel.ι p ≫ T.arrow)
  have h := hTm.le (j := Subobject.mk (kernel.ι p ≫ T.arrow)) ⟨fun h ↦ hK (h.of_iso e.symm),
    ((hνT.trans_lt hTK).trans_eq (W.slope_eq_of_iso e).symm).le⟩
  rw [AbelianK0.of_congr e] at h
  -- This is `ShortComplex.kernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact := kernelSequence_shortExact p
  exact hlt.ne_top ((slope_X₃_eq_top_iff hS).2 h)

variable [IsNoetherianObject E]

/-- If `E` has a nonzero subobject of slope at least `ν`, the greatest subobject all of whose
quotients have slope at least `ν` is nonzero. -/
private lemma exists_isGreatest_quotientsGE
    (hW : (Set.range fun A : Subobject E ↦ (W.centralCharge (AbelianK0.of (A : C))).im).IsWF)
    {ν : WithTop ℝ} {L : Subobject E} (hL : ¬ IsZero (L : C)) (hν : ν ≤ W.slope (L : C)) :
    ∃ T : Subobject E, ¬ IsZero (T : C) ∧
      IsGreatest {T' : Subobject E | quotientsGE W ν (T' : C)} T := by
  obtain ⟨T', hT'₀, hT'⟩ := exists_quotientsGE hW hL hν
  obtain ⟨T, hT⟩ := (quotientsGE W ν).exists_isGreatest_subobject E
  exact ⟨T, fun h ↦ hT'₀ (h.of_mono (Subobject.ofLE _ _ (hT.2 hT'))), hT⟩

/-- A nonzero object `E` has a nonzero subobject of largest slope. -/
private lemma exists_forall_slope_le
    (hW : (Set.range fun A : Subobject E ↦ (W.centralCharge (AbelianK0.of (A : C))).im).IsWF)
    (hE : ¬ IsZero E) :
    ∃ T : Subobject E, ¬ IsZero (T : C) ∧
      ∀ L : Subobject E, ¬ IsZero (L : C) → W.slope (L : C) ≤ W.slope (T : C) := by
  have hE' : ¬ IsZero ((⊤ : Subobject E) : C) := fun h ↦
    hE (h.of_iso (asIso (⊤ : Subobject E).arrow).symm)
  -- Among the nonzero greatest subobjects with all quotients of slope at least `ν`, for the various
  -- `ν`, take one `T₀` of least imaginary part.
  obtain ⟨T₀, hT₀m⟩ := Set.IsPWO.exists_minimalFor
    (fun A : Subobject E ↦ (W.centralCharge (AbelianK0.of (A : C))).im)
    {T | ¬ IsZero (T : C) ∧ ∃ ν, IsGreatest {T' : Subobject E | quotientsGE W ν (T' : C)} T}
    (hW.mono (Set.image_subset_range _ _)).isPWO
    ((exists_isGreatest_quotientsGE hW hE' le_rfl).imp fun _ h ↦ ⟨h.1, _, h.2⟩)
  obtain ⟨hT₀, ν₀, hν₀⟩ := hT₀m.prop
  refine ⟨T₀, hT₀, fun L hL ↦ ?_⟩
  rcases le_total (W.slope (L : C)) ν₀ with h | h
  · exact h.trans hν₀.1.le_slope
  -- Otherwise the greatest `T₁` for the slope of `L` lies in `T₀`, with at least its imaginary
  -- part, so `T₀ / T₁` has slope `⊤`.
  obtain ⟨T₁, hT₁₀, hT₁⟩ := exists_isGreatest_quotientsGE hW hL le_rfl
  have hle : T₁ ≤ T₀ := hν₀.2 fun Q p _ ↦ h.trans (hT₁.1 p)
  -- This is `ShortComplex.cokernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (cokernel.condition (Subobject.ofLE T₁ T₀ hle))).ShortExact :=
    cokernelSequence_shortExact _
  have hQ := (slope_X₃_eq_top_iff hS).2 (hT₀m.le (j := T₁) ⟨hT₁₀, _, hT₁⟩)
  exact (le_min hT₁.1.le_slope (le_top.trans_eq hQ.symm)).trans
    (min_slope_X₁_slope_X₃_le_slope_X₂ hS)

/-- A nonzero object `E` has a *maximal destabilising subobject*: a semistable subobject `M` that
contains every subobject of slope at least its own. -/
private lemma exists_isSemistable_forall_mk_le
    (hW : (Set.range fun A : Subobject E ↦ (W.centralCharge (AbelianK0.of (A : C))).im).IsWF)
    (hE : ¬ IsZero E) :
    ∃ M : Subobject E, W.IsSemistable (M : C) ∧
      ∀ ⦃Y : C⦄ (i : Y ⟶ E) [Mono i], W.slope (M : C) ≤ W.slope Y → Subobject.mk i ≤ M := by
  obtain ⟨T, hT, hmax⟩ := exists_forall_slope_le hW hE
  replace hmax ⦃Y : C⦄ (i : Y ⟶ E) [Mono i] (hY : ¬ IsZero Y) : W.slope Y ≤ W.slope (T : C) := by
    rw [← W.slope_eq_of_iso (Subobject.underlyingIso i)]
    exact hmax _ fun h ↦ hY (h.of_iso (Subobject.underlyingIso i).symm)
  -- `M` is the greatest subobject all of whose quotients have slope at least the largest slope.
  obtain ⟨M, hM₀, hM⟩ := exists_isGreatest_quotientsGE hW hT le_rfl
  have hTM := hM.1.le_slope
  refine ⟨M, isSemistable_iff.2 ⟨hM₀, fun Y i _ hY ↦ (hmax (i ≫ M.arrow) hY).trans hTM⟩,
    fun Y i _ hY ↦ hM.2 ?_⟩
  -- A quotient of `Y` of slope less than the largest slope would have a kernel of larger slope.
  refine (quotientsGE W _).prop_of_iso (Subobject.underlyingIso i).symm fun Q p _ ↦
    not_lt.1 fun hlt ↦ ?_
  have hTY := hTM.trans hY
  obtain ⟨hK, hYK⟩ := slope_lt_slope_kernel W p (hlt.trans_le hTY)
  exact (hTY.trans_lt hYK).not_ge (hmax (kernel.ι p ≫ i) hK)

/-! ### Existence of Harder–Narasimhan filtrations -/

/-- If `M` is a subobject of `X` containing every subobject of slope at least `μ(M)`, then every
factor of a Harder–Narasimhan filtration of `X / M` has slope less than `μ(M)`. -/
private lemma slope_factor_lt {X : C} {M : Subobject X}
    (hmax : ∀ ⦃Y : C⦄ (i : Y ⟶ X) [Mono i], W.slope (M : C) ≤ W.slope Y → Subobject.mk i ≤ M)
    (G : W.HNFiltration (cokernel M.arrow)) {j : ℕ} (hj : j < G.n) :
    W.slope (G.factor j) < W.slope (M : C) := by
  obtain ⟨m, hm⟩ := G.exists_mono_factor_zero
  refine (G.phase_factor_le (Nat.zero_le j) hj).trans_lt (not_le.1 fun hle ↦
    (G.isSemistable_factor 0 (by omega)).not_isZero ?_)
  -- The preimage `L` in `X` of the first factor has slope at least `μ(M)`, so it lies in `M`.
  -- This is `ShortComplex.cokernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (cokernel.condition M.arrow)).ShortExact :=
    cokernelSequence_shortExact _
  have hL := hmax (pullback.snd m (cokernel.π M.arrow)) ((le_min le_rfl hle).trans
    (by simpa using min_slope_X₁_slope_X₃_le_slope_X₂ (W := W) (hS.pull m)))
  have h : pullback.snd m (cokernel.π M.arrow) ≫ cokernel.π M.arrow = 0 := by
    rw [← Subobject.ofMkLE_arrow hL, Category.assoc, cokernel.condition, comp_zero]
  rw [← pullback.condition] at h
  exact .of_epi_eq_zero _ (zero_of_comp_mono m h)

variable (W)

/-- **Existence of Harder–Narasimhan filtrations for a weak stability function.** A Noetherian
object `E` has a Harder–Narasimhan filtration as soon as the imaginary parts of the central charges
of its subobjects form a well-founded set of real numbers. -/
theorem nonempty_hnFiltration_of_isNoetherianObject_of_isWF (E : C) [IsNoetherianObject E]
    (hW : (Set.range fun A : Subobject E ↦ (W.centralCharge (AbelianK0.of (A : C))).im).IsWF) :
    Nonempty (W.HNFiltration E) := by
  revert hW
  refine isNoetherianObject_induction (motive := fun X ↦ (Set.range fun A : Subobject X ↦
    (W.centralCharge (AbelianK0.of (A : C))).im).IsWF → Nonempty (W.HNFiltration X))
    (fun X _ ih hW ↦ ?_) E
  by_cases hX : IsZero X
  · exact ⟨.ofIsZero hX⟩
  obtain ⟨M, hM, hmax⟩ := exists_isSemistable_forall_mk_le hW hX
  obtain ⟨G⟩ := ih (cokernel.π M.arrow) (fun _ ↦ hM.not_isZero (.of_mono_eq_zero M.arrow
    (eq_zero_of_mono_cokernel _))) (isWF_range_im_of_epi (cokernel.π M.arrow) hW)
  -- This is `ShortComplex.cokernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (cokernel.condition M.arrow)).ShortExact :=
    cokernelSequence_shortExact _
  exact ⟨.ofShortExact hS (.single hM) G (ObjectProperty.HomVanishing.phase_eq_of_iso _)
    fun i hi j hj ↦ (slope_factor_lt hmax G hj).trans_eq
      (Abelian.HNFiltration.phase_factor_eq_of_isSemistable _ hM hi).symm⟩

/-- **The Harder–Narasimhan property of a weak stability function.** If every object is Noetherian
and the imaginary parts of the central charges of the subobjects of each object form a well-founded
set, then `W` has the Harder–Narasimhan property. The second condition holds when the image of
`Im Z` is discrete (`CategoryTheory.WeakStabilityFunction.isWF_range_im_of_discreteTopology`). -/
theorem hasHNProperty_of_isNoetherianObject_of_isWF [∀ E : C, IsNoetherianObject E]
    (hW : ∀ E : C,
      (Set.range fun A : Subobject E ↦ (W.centralCharge (AbelianK0.of (A : C))).im).IsWF) :
    W.HasHNProperty :=
  ⟨fun E ↦ W.nonempty_hnFiltration_of_isNoetherianObject_of_isWF E (hW E)⟩

/-- If the image of `Im Z` is discrete in `ℝ`, the imaginary parts of the central charges of objects
form a well-founded set. -/
theorem isWF_range_im_of_discreteTopology
    (h : DiscreteTopology (Set.range fun x : AbelianK0 C ↦ (W.centralCharge x).im)) :
    (Set.range fun X : C ↦ (W.centralCharge (AbelianK0.of X)).im).IsWF := by
  rw [← isDiscrete_iff_discreteTopology] at h
  -- The image of `Im Z` is a discrete subgroup of `ℝ`, so it is closed.
  have hcl : IsClosed (Set.range fun x : AbelianK0 C ↦ (W.centralCharge x).im) := by
    have hrange : (Set.range fun x : AbelianK0 C ↦ (W.centralCharge x).im) =
        (Complex.imAddGroupHom.comp W.centralCharge).range := by
      ext
      simp
    rw [hrange] at h ⊢
    exact AddSubgroup.isClosed_of_isDiscrete _ h
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  -- A strictly decreasing sequence of imaginary parts would be an infinite subset of the
  -- intersection of the image with `[0, f 0]`.
  refine Set.infinite_range_of_injective hf.injective
    ((Metric.finite_isBounded_inter_isClosed h (Metric.isBounded_Icc 0 (f 0)) hcl).subset ?_)
  rintro _ ⟨n, rfl⟩
  obtain ⟨X, hX⟩ := hmem n
  refine ⟨⟨?_, hf.antitone (Nat.zero_le n)⟩, AbelianK0.of X, hX⟩
  rw [← hX]
  exact W.im_centralCharge_nonneg X

/-- **Macrì–Schmidt, Remark 4.14.** If every object is Noetherian and the image of `Im Z` is
discrete in `ℝ`, then `W` has the Harder–Narasimhan property. -/
theorem hasHNProperty_of_isNoetherianObject_of_discreteTopology [∀ E : C, IsNoetherianObject E]
    (h : DiscreteTopology (Set.range fun x : AbelianK0 C ↦ (W.centralCharge x).im)) :
    W.HasHNProperty :=
  W.hasHNProperty_of_isNoetherianObject_of_isWF fun _ ↦
    (W.isWF_range_im_of_discreteTopology h).mono
    (Set.range_subset_iff.2 fun _ ↦ Set.mem_range_self _)

end WeakStabilityFunction

end CategoryTheory
