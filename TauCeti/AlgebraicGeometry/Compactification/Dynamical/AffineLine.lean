/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.AffineLine
public import TauCeti.AlgebraicGeometry.Compactification.Dynamical
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Infinity
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Power maps of the affine line as dynamical correspondences

Over a commutative ring `R`, the identity and the power map `t ↦ t ^ n` of the affine line
`𝔸¹_R = Spec R[t]` form a correspondence, which the projective line compactifies: the power map
extends to the coordinate power `[x₀ : x₁] ↦ [x₀ ^ n : x₁ ^ n]`
(`TauCeti.AlgebraicGeometry.projectiveLine.powerCorrespondence`). For `R = 𝔽_p` and `n = p` the
power map is the Frobenius. The boundary is the point at infinity, the zero of `1 / t`, and the
coordinate power pulls its ideal sheaf `I∞` back to `I∞ ^ n`.

For `n > 0`, with the point at infinity as negative boundary and an empty positive boundary, this
is a dynamical compactification, strictly dynamical for `n ≥ 2` with ratio `1 / n`: the power map
strictly contracts the point at infinity. With the point at infinity as positive boundary instead
it is again a dynamical compactification, but for `n > 0` over a nontrivial ring it is not
strictly dynamical: the power map does not strictly expand the point at infinity.

For `n > 0`, over a nontrivial ring, neither of the two is compactly dynamical: the point at
infinity is nonempty with empty interior in `ℙ¹_R`, so it does not lie in its own interior. For
`n ≥ 2` the power map thus contracts the point at infinity strictly but not compactly.

## Main definitions

* `TauCeti.AlgebraicGeometry.projectiveLine.powerCorrespondence`: the compactification by the
  projective line of the correspondence `(id, t ↦ t ^ n)` on the affine line.
* `TauCeti.AlgebraicGeometry.projectiveLine.powerDynamicalNegative`,
  `TauCeti.AlgebraicGeometry.projectiveLine.powerDynamicalPositive`: its dynamical
  compactifications with the point at infinity as negative and as positive boundary.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.isStrictDynamical_powerDynamicalNegative`: for
  `n ≥ 2`, the point at infinity is strictly contracted.
* `TauCeti.AlgebraicGeometry.projectiveLine.not_isStrictDynamical_powerDynamicalPositive`: for
  `n > 0`, over a nontrivial ring, it is not strictly expanded.
* `TauCeti.AlgebraicGeometry.projectiveLine.not_isCompactDynamical_powerDynamicalNegative`,
  `TauCeti.AlgebraicGeometry.projectiveLine.not_isCompactDynamical_powerDynamicalPositive`: for
  `n > 0`, over a nontrivial ring, it is neither compactly contracted nor compactly expanded.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Definition 2.1.19 and
  Remark 2.1.20: the Frobenius example, which the power map generalizes.
-/

public section

open CategoryTheory CategoryTheory.Limits Polynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry Scheme.IdealSheafData

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The identity and the power map `t ↦ t ^ n` of the affine line agree over the base, so they
form a correspondence. -/
theorem powerCorrespondence_condition :
    𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[X])) =
      Spec.map (CommRingCat.ofHom (expand R n).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R[X])) :=
  -- `(expand R n).toRingHom` is the coercion of the `R`-algebra map `expand R n` to a ring map.
  (Category.id_comp _).trans (Spec.map_algHom_comp_map_algebraMap (expand R n)).symm

/-- The compactification by the projective line of the correspondence `(id, t ↦ t ^ n)` on the
affine line: its first projection is the identity of the projective line and its second
projection is the coordinate power `[x₀ : x₁] ↦ [x₀ ^ n : x₁ ^ n]`. For `R = 𝔽_p` and `n = p` the
power map is the Frobenius. -/
-- The ambient scheme and the pair map must compute for the boundary ideals below.
@[expose, implicit_reducible]
noncomputable def powerCorrespondence :
    CorrespondenceCompactification (𝟙 _) _ (powerCorrespondence_condition R n) :=
  -- The identity and the coordinate power of the projective line agree over the base.
  have hc : 𝟙 _ ≫ (denseCompactification R).obj.p =
      coordinatePower R n ≫ (denseCompactification R).obj.p :=
    (Category.id_comp _).trans (comp_over (coordinatePower R n) (Spec (.of R))).symm
  { space := (denseCompactification R).obj
    ambient := projectiveLine R
    pairMap := pullback.lift (𝟙 _) (coordinatePower R n) hc
    j := polynomialChartι R 0
    isPullback := by
      refine IsOpenImmersion.isPullback _ _ _ _ (pullback.hom_ext ?_ ?_) ?_
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
          Category.id_comp, Compactification.prod_j_fst, denseCompactification_j]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Compactification.prod_j_snd, denseCompactification_j,
          polynomialChartι_comp_coordinatePower]
      -- Both projections map the affine-line chart into itself.
      · simp only [Compactification.prod_opensRange, Scheme.Hom.preimage_inf,
          ← Scheme.Hom.comp_preimage, pullback.lift_fst, pullback.lift_snd, denseCompactification_j,
          Scheme.Hom.id_preimage, opensRange_polynomialChartι, inf_eq_left]
        exact basicOpen_coord_le_preimage_coordinatePower R 0 n
    isProper_pairMap :=
      -- Followed by the first projection, the pair map is the identity.
      have : IsProper (pullback.lift (𝟙 _) (coordinatePower R n) hc ≫
          pullback.fst (denseCompactification R).obj.p (denseCompactification R).obj.p) := by
        rw [pullback.lift_fst]
        infer_instance
      IsProper.of_comp _ (pullback.fst _ _) }

@[simp]
theorem powerCorrespondence_space :
    (powerCorrespondence R n).space = (denseCompactification R).obj :=
  rfl

@[simp]
theorem powerCorrespondence_ambient : (powerCorrespondence R n).ambient = projectiveLine R :=
  rfl

@[simp]
theorem powerCorrespondence_j : (powerCorrespondence R n).j = polynomialChartι R 0 :=
  rfl

/-- The first projection of the compactified power correspondence is the identity. -/
@[simp]
theorem powerCorrespondence_fst : (powerCorrespondence R n).fst = 𝟙 _ := by
  rw [← CorrespondenceCompactification.pairMap_fst]
  -- The pair map is the morphism to the fibre product with components `𝟙` and the power.
  exact pullback.lift_fst _ _ _

/-- The second projection of the compactified power correspondence is the coordinate power. -/
@[simp]
theorem powerCorrespondence_snd : (powerCorrespondence R n).snd = coordinatePower R n := by
  rw [← CorrespondenceCompactification.pairMap_snd]
  -- The pair map is the morphism to the fibre product with components `𝟙` and the power.
  exact pullback.lift_snd _ _ _

/-- The compactified power correspondence with the point at infinity as positive boundary and an
empty negative boundary. It is a dynamical compactification since the coordinate power pulls the
ideal sheaf `I∞` of the point at infinity back to `I∞ ^ n`, but for `n > 0` it is not strictly
dynamical over a nontrivial ring (`not_isStrictDynamical_powerDynamicalPositive`). -/
@[expose, implicit_reducible]
noncomputable def powerDynamicalPositive :
    DynamicalCompactification (𝟙 _) _ (powerCorrespondence_condition R n) where
  toCorrespondenceCompactification := powerCorrespondence R n
  positive := (infinitySection R).ker
  negative := ⊤
  boundary := by simpa using compl_support_ker_infinitySection R
  expanded := by
    -- `I∞ ^ n` has the support of `I∞` for `n > 0`, and is the unit ideal for `n = 0`.
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [powerCorrespondence_snd, comap_coordinatePower_ker_infinitySection, pow_zero,
        one_eq_top, support_top, bot_le]
    · simp only [powerCorrespondence_fst, powerCorrespondence_snd, comap_id,
        comap_coordinatePower_ker_infinitySection, support_pow _ _ hn.ne', le_refl]
  contracted := by simp

@[simp]
theorem powerDynamicalPositive_toCorrespondenceCompactification :
    (powerDynamicalPositive R n).toCorrespondenceCompactification = powerCorrespondence R n :=
  (rfl)

@[simp]
theorem powerDynamicalPositive_positive :
    (powerDynamicalPositive R n).positive = (infinitySection R).ker :=
  rfl

@[simp]
theorem powerDynamicalPositive_negative : (powerDynamicalPositive R n).negative = ⊤ :=
  rfl

@[simp]
theorem powerDynamicalPositive_fst : (powerDynamicalPositive R n).fst = 𝟙 _ :=
  powerCorrespondence_fst R n

@[simp]
theorem powerDynamicalPositive_snd : (powerDynamicalPositive R n).snd = coordinatePower R n :=
  powerCorrespondence_snd R n

variable {n}

/-- The compactified power correspondence with the point at infinity as negative boundary and an
empty positive boundary, for `n > 0`. It is a dynamical compactification since the coordinate
power pulls the ideal sheaf `I∞` of the point at infinity back to `I∞ ^ n`, which has the same
support. -/
@[expose, implicit_reducible]
noncomputable def powerDynamicalNegative (hn : 0 < n) :
    DynamicalCompactification (𝟙 _) _ (powerCorrespondence_condition R n) where
  toCorrespondenceCompactification := powerCorrespondence R n
  positive := ⊤
  negative := (infinitySection R).ker
  boundary := by simpa using compl_support_ker_infinitySection R
  expanded := by simp
  contracted := by
    simp only [powerCorrespondence_fst, powerCorrespondence_snd, comap_id,
      comap_coordinatePower_ker_infinitySection, support_pow _ _ hn.ne', le_refl]

@[simp]
theorem powerDynamicalNegative_toCorrespondenceCompactification (hn : 0 < n) :
    (powerDynamicalNegative R hn).toCorrespondenceCompactification = powerCorrespondence R n :=
  (rfl)

@[simp]
theorem powerDynamicalNegative_positive (hn : 0 < n) : (powerDynamicalNegative R hn).positive = ⊤ :=
  rfl

@[simp]
theorem powerDynamicalNegative_negative (hn : 0 < n) :
    (powerDynamicalNegative R hn).negative = (infinitySection R).ker :=
  rfl

@[simp]
theorem powerDynamicalNegative_fst (hn : 0 < n) : (powerDynamicalNegative R hn).fst = 𝟙 _ :=
  powerCorrespondence_fst R n

@[simp]
theorem powerDynamicalNegative_snd (hn : 0 < n) :
    (powerDynamicalNegative R hn).snd = coordinatePower R n :=
  powerCorrespondence_snd R n

/-- **The power map strictly contracts the point at infinity**: for `n ≥ 2`, the dynamical
compactification with negative boundary at infinity is strictly dynamical. The second projection
pulls the ideal sheaf `I∞` back to `I∞ ^ n`, so `p₁*D⁻ ≤ (1 / n) p₂*D⁻`. -/
theorem isStrictDynamical_powerDynamicalNegative (hn : 1 < n) :
    (powerDynamicalNegative R (zero_lt_one.trans hn)).IsStrictDynamical := by
  -- The unit ideal sheaf is idempotent.
  have htop (k : ℕ) : (⊤ : (projectiveLine R).IdealSheafData) ^ k = ⊤ := by
    rw [← one_eq_top, one_pow]
  refine (DynamicalCompactification.isStrictDynamical_iff _).mpr ⟨1, n, one_pos, hn, ?_, ?_⟩ <;>
    simp only [powerDynamicalNegative_positive, powerDynamicalNegative_negative,
      powerDynamicalNegative_fst, powerDynamicalNegative_snd, comap_top, comap_id,
      comap_coordinatePower_ker_infinitySection, htop, pow_one, le_refl]

/-- **The power map does not compactly contract the point at infinity**: for `n > 0`, over a
nontrivial ring, the dynamical compactification with negative boundary at infinity is not compactly
dynamical. Both projections pull the negative boundary back to subschemes supported on the point
at infinity, which is nonempty with empty interior. -/
theorem not_isCompactDynamical_powerDynamicalNegative [Nontrivial R] (hn : 0 < n) :
    ¬ (powerDynamicalNegative R hn).IsCompactDynamical := by
  rw [DynamicalCompactification.isCompactDynamical_iff]
  rintro ⟨-, h⟩
  simp only [powerDynamicalNegative_negative, powerDynamicalNegative_fst,
    powerDynamicalNegative_snd, comap_id, comap_coordinatePower_ker_infinitySection,
    support_pow _ _ hn.ne'] at h
  -- `h` puts the point at infinity inside its own interior, so the point at infinity would be
  -- open in the ambient scheme, which is `projectiveLine R` (`powerCorrespondence_ambient`).
  exact not_isOpen_support_ker_infinitySection R (subset_interior_iff_isOpen.mp h)

/-- **The power map does not strictly expand the point at infinity**: for `n > 0`, over a
nontrivial ring, the dynamical compactification with positive boundary at infinity is not strictly
dynamical, since `I∞ ^ a ≤ (p₂*I∞) ^ b = I∞ ^ (n * b)` fails for `a < b`. -/
theorem not_isStrictDynamical_powerDynamicalPositive [Nontrivial R] (hn : 0 < n) :
    ¬ (powerDynamicalPositive R n).IsStrictDynamical := by
  rw [DynamicalCompactification.isStrictDynamical_iff]
  rintro ⟨a, b, -, hab, h, -⟩
  simp only [powerDynamicalPositive_positive, powerDynamicalPositive_fst,
    powerDynamicalPositive_snd, comap_id, comap_coordinatePower_ker_infinitySection,
    ← pow_mul] at h
  -- On the projective line, `I∞ ^ a ≤ I∞ ^ (n * b)` forces `b ≤ n * b ≤ a < b`.
  exact (Nat.le_mul_of_pos_left b hn).not_gt
    (((ker_infinitySection_pow_le_pow_iff R).mp h).trans_lt hab)

/-- **The power map does not compactly expand the point at infinity**: for `n > 0`, over a
nontrivial ring, the dynamical compactification with positive boundary at infinity is not compactly
dynamical. Both projections pull the positive boundary back to subschemes supported on the point
at infinity, which is nonempty with empty interior. -/
theorem not_isCompactDynamical_powerDynamicalPositive [Nontrivial R] (hn : 0 < n) :
    ¬ (powerDynamicalPositive R n).IsCompactDynamical := by
  rw [DynamicalCompactification.isCompactDynamical_iff]
  rintro ⟨h, -⟩
  simp only [powerDynamicalPositive_positive, powerDynamicalPositive_fst,
    powerDynamicalPositive_snd, comap_id, comap_coordinatePower_ker_infinitySection,
    support_pow _ _ hn.ne'] at h
  -- `h` puts the point at infinity inside its own interior, so the point at infinity would be
  -- open in the ambient scheme, which is `projectiveLine R` (`powerCorrespondence_ambient`).
  exact not_isOpen_support_ker_infinitySection R (subset_interior_iff_isOpen.mp h)

end TauCeti.AlgebraicGeometry.projectiveLine
