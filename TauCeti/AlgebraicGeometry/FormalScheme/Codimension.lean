/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Noetherian
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.ClosedImmersion
public import TauCeti.RingTheory.AdicRing.Quotient
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import Mathlib.RingTheory.Ideal.Height

import Mathlib.Tactic.ENatToNat
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Stalk
import TauCeti.RingTheory.CohenMacaulay.Codimension
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# The codimension of a morphism of formal schemes

For a morphism `f : Z ⟶ X` of formal schemes and a point `z` of `Z`, the *local codimension*
`TauCeti.FormalScheme.localCodim f z` is `dim 𝒪_{X,f(z)} - dim 𝒪_{Z,z}`, the difference of the
Krull dimensions of the local rings. The *codimension* `TauCeti.FormalScheme.codim f` is the
infimum of the local codimensions over the points of `Z`, which is `⊤` exactly when `Z` is empty
(for `X` locally noetherian). For a closed formal subscheme `Z` of `X` these are the local and
global codimensions of `Z` in `X` of Zhang's Appendix B.1.

As for the dimension of a formal scheme, the codimension is measured by local rings, not by the
underlying spaces. With the maximal-ideal-adic topology the formal spectrum of `ℤ_p⟦t⟧` is a single
point, and so is its closed formal subscheme `V(t) = Spf ℤ_p`, but `V(t)` has codimension `1`: the
local rings `ℤ_p⟦t⟧` and `ℤ_p` have dimensions `2` and `1`.

A morphism with surjective maps on local rings, such as a closed immersion, does not raise the
dimension of local rings. So if `Z → Z'` is such a morphism, then the codimension of `Z' → X` is at
most that of the composite `Z → X`: a smaller closed formal subscheme has larger codimension.

For a noetherian adic ring `A` and an ideal `𝔞`, the local ring of `Spf A` at an open prime `𝔭`
has dimension `ht 𝔭`, so the local codimension of `Spf (A ⧸ 𝔞) → Spf A` at `𝔭` is
`ht 𝔭 - ht (𝔭 / 𝔞)`. This is always at least `ht 𝔞`
(`Ideal.height_add_height_map_quotientMk_le`), so the codimension of `Spf (A ⧸ 𝔞)` in `Spf A` is at
least the height of `𝔞`. If `A` is Cohen–Macaulay, the infimum of `ht 𝔭 - ht (𝔭 / 𝔞)` over
maximal ideals containing `𝔞` is `ht 𝔞` (`Ideal.iInf_isMaximal_height_sub_height_map_quotientMk`).
Every maximal ideal is open, so the codimension of `Spf (A ⧸ 𝔞)` in `Spf A` is then `ht 𝔞`.
Without the Cohen–Macaulay hypothesis the inequality can be strict. In
`k⟦x, y, z⟧ ⧸ (x z, y z)`, a plane and a line through the origin, the line `V(x, y)` has height
`0` but codimension `1`.

## Main definitions

* `TauCeti.FormalScheme.localCodim`: the local codimension `dim 𝒪_{X,f(z)} - dim 𝒪_{Z,z}`.
* `TauCeti.FormalScheme.codim`: the infimum of the local codimensions.

## Main results

* `TauCeti.FormalScheme.coe_localCodim_add_ringKrullDim_stalk`: if the source stalk has dimension
  at most that of the target stalk, its dimension plus the local codimension equals the target
  stalk dimension.
* `TauCeti.FormalScheme.localCodim_comp`: the local codimension of a composite of morphisms that do
  not raise the dimensions of the local rings is the sum of the local codimensions;
  `TauCeti.FormalScheme.localCodim_comp_of_isClosedImmersion` is the case of closed immersions.
* `TauCeti.FormalScheme.localCodim_eq_of_add_localCodim_eq`: for `W ⟶ Z ⟶ X`, if the local
  codimension of `W` in `X` is the sum of `n` and that of `Z`, the local ring of `X` has a maximal
  ideal of finite height, for instance because it is noetherian, and `Z ⟶ X` does not raise the
  dimension of the local rings, then the local codimension of `W` in `Z` is `n`;
  `TauCeti.FormalScheme.localCodim_eq_of_add_localCodim_eq_of_isClosedImmersion` is the case of a
  closed immersion `Z ⟶ X`.
* `TauCeti.FormalScheme.localCodim_eq_height_ker_stalkMap`: if `f` is surjective on the local rings
  at `z` and `𝒪_{X,f(z)}` is Cohen–Macaulay, the local codimension is the height of the kernel of
  `𝒪_{X,f(z)} → 𝒪_{Z,z}`.
* `TauCeti.FormalScheme.codim_eq_top_iff`: over a locally noetherian formal scheme, the
  codimension is `⊤` exactly for an empty source.
* `TauCeti.FormalScheme.codim_le_codim_comp`: precomposing with a morphism that is surjective on
  local rings does not lower the codimension.
* `TauCeti.FormalScheme.localCodim_eq_of_isOpenImmersion`: local codimension agrees at corresponding
  points in a commuting square with vertical open immersions.
* `TauCeti.FormalScheme.localCodim_ofSpfMap`: for a continuous homomorphism `φ` of noetherian
  adic rings, the local codimension of `Spf φ` at `𝔮` is `ht (φ⁻¹ 𝔮) - ht 𝔮`.
* `TauCeti.FormalScheme.height_le_codim_ofSpfMap_quotientMk`: `Spf (A ⧸ 𝔞)` has codimension at
  least `ht 𝔞` in `Spf A`.
* `TauCeti.FormalScheme.codim_ofSpfMap_quotientMk`: if `A` is Cohen–Macaulay, `Spf (A ⧸ 𝔞)` has
  codimension `ht 𝔞` in `Spf A`.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  Appendix B.1.
* H. Matsumura, *Commutative Ring Theory*, Theorem 17.4, for heights in Cohen–Macaulay rings.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

/-- The **local codimension** of a morphism `f : Z ⟶ X` of formal schemes at a point `z` of `Z`:
the Krull dimension of the local ring `𝒪_{X,f(z)}` minus that of `𝒪_{Z,z}`, with truncated
subtraction (`TauCeti.FormalScheme.coe_localCodim_add_ringKrullDim_stalk`). For a closed formal
subscheme `Z` of `X` it is the codimension of `Z` in `X` at `z`, measured by local rings rather
than by the underlying spaces. -/
noncomputable def localCodim (f : Z ⟶ X) (z : Z) : ℕ∞ :=
  (maximalIdeal (X.presheaf.stalk (f.hom.base z))).height -
    (maximalIdeal (Z.presheaf.stalk z)).height

/-- The **codimension** of a morphism `f : Z ⟶ X` of formal schemes: the infimum over the points
of `Z` of the local codimensions. It is `⊤` when `Z` is empty. -/
noncomputable def codim (f : Z ⟶ X) : ℕ∞ :=
  ⨅ z, localCodim f z

/-! ### Local codimension -/

section LocalCodim

variable (f : Z ⟶ X) (z : Z)

theorem localCodim_def : localCodim f z =
    (maximalIdeal (X.presheaf.stalk (f.hom.base z))).height -
      (maximalIdeal (Z.presheaf.stalk z)).height :=
  (rfl)

variable {f z} in
/-- The local codimension is the difference of the Krull dimensions of the local rings. -/
theorem localCodim_eq_sub {a b : ℕ∞} (ha : ringKrullDim (X.presheaf.stalk (f.hom.base z)) = a)
    (hb : ringKrullDim (Z.presheaf.stalk z) = b) : localCodim f z = a - b := by
  rw [localCodim_def]
  congr 1
  · exact WithBot.coe_injective (maximalIdeal_height_eq_ringKrullDim.trans ha)
  · exact WithBot.coe_injective (maximalIdeal_height_eq_ringKrullDim.trans hb)

/-- If the local ring `𝒪_{Z,z}` has dimension at most that of `𝒪_{X,f(z)}`, the local
codimension of `f` at `z` is the difference of their dimensions. -/
theorem coe_localCodim_add_ringKrullDim_stalk
    (h : ringKrullDim (Z.presheaf.stalk z) ≤ ringKrullDim (X.presheaf.stalk (f.hom.base z))) :
    (localCodim f z : WithBot ℕ∞) + ringKrullDim (Z.presheaf.stalk z) =
      ringKrullDim (X.presheaf.stalk (f.hom.base z)) := by
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim] at h ⊢
  rw [localCodim_def]
  exact_mod_cast tsub_add_cancel_of_le (WithBot.coe_le_coe.mp h)

/-- The local codimension is finite when the target local ring has finite Krull dimension,
for instance over a locally noetherian formal scheme. -/
theorem localCodim_lt_top [(maximalIdeal (X.presheaf.stalk (f.hom.base z))).FiniteHeight] :
    localCodim f z < ⊤ :=
  (tsub_le_self.trans_lt (Ideal.height_lt_top_of_isPrime)).trans_eq' (localCodim_def f z)

variable {f z} in
/-- **The local codimension at a Cohen–Macaulay point.** If `𝒪_{X,f(z)}` is Cohen–Macaulay and
surjects onto `𝒪_{Z,z}`, then the local codimension of `f` at `z` is the height of the kernel. -/
theorem localCodim_eq_height_ker_stalkMap [Ring.IsCohenMacaulay (X.presheaf.stalk (f.hom.base z))]
    (hf : Function.Surjective (f.hom.stalkMap z)) :
    localCodim f z = (RingHom.ker (f.hom.stalkMap z).hom).height := by
  have h := (Ring.isCohenMacaulay_iff_of_isLocalRing.1
    (inferInstanceAs (Ring.IsCohenMacaulay (X.presheaf.stalk (f.hom.base z)))))
      |>.height_add_ringKrullDim_quotient_of_ne_top (RingHom.ker_ne_top (f.hom.stalkMap z).hom)
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf),
    ← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim] at h
  have : IsNoetherianRing (Z.presheaf.stalk z) :=
    isNoetherianRing_of_surjective _ _ (f.hom.stalkMap z).hom hf
  rw [localCodim_def, ← (by exact_mod_cast h : _ + _ = (maximalIdeal (X.presheaf.stalk _)).height),
    (ENat.addLECancellable_of_ne_top Ideal.height_ne_top_of_isPrime).add_tsub_cancel_right]

@[simp]
theorem localCodim_id (x : X) : localCodim (𝟙 X) x = 0 := by
  rw [localCodim_def, InducedCategory.id_hom, LocallyRingedSpace.id_toHom,
    PresheafedSpace.id_base, TopCat.id_app, tsub_self]

/-- Precomposing with a morphism `g : Z ⟶ Y` that is surjective on the local ring at `z` does not
lower the local codimension: `𝒪_{Z,z}` is a quotient of `𝒪_{Y,g(z)}`, so it has no larger
dimension. -/
theorem localCodim_le_localCodim_comp (g : Z ⟶ Y) (f : Y ⟶ X) (z : Z)
    (hg : Function.Surjective (g.hom.stalkMap z)) :
    localCodim f (g.hom.base z) ≤ localCodim (g ≫ f) z := by
  have h : (maximalIdeal (Z.presheaf.stalk z)).height ≤
      (maximalIdeal (Y.presheaf.stalk (g.hom.base z))).height := by
    rw [← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim,
      maximalIdeal_height_eq_ringKrullDim]
    exact ringKrullDim_le_of_surjective (g.hom.stalkMap z).hom hg
  rw [localCodim_def, localCodim_def, InducedCategory.comp_hom, LocallyRingedSpace.comp_base,
    TopCat.comp_app]
  exact tsub_le_tsub_left h _

/-- **Local codimensions add up.** If `g : Z ⟶ Y` and `f : Y ⟶ X` do not raise the dimension of the
local rings at `z` and at `g(z)`, for instance if they are surjective on these local rings, then the
local codimension of `g ≫ f` at `z` is the sum of those of `f` at `g(z)` and of `g` at `z`. -/
theorem localCodim_comp (g : Z ⟶ Y) (f : Y ⟶ X) (z : Z)
    (hg : ringKrullDim (Z.presheaf.stalk z) ≤ ringKrullDim (Y.presheaf.stalk (g.hom.base z)))
    (hf : ringKrullDim (Y.presheaf.stalk (g.hom.base z)) ≤
      ringKrullDim (X.presheaf.stalk (f.hom.base (g.hom.base z)))) :
    localCodim (g ≫ f) z = localCodim f (g.hom.base z) + localCodim g z := by
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    WithBot.coe_le_coe] at hg hf
  rw [localCodim_def, localCodim_def, localCodim_def, InducedCategory.comp_hom,
    LocallyRingedSpace.comp_base, TopCat.comp_app]
  exact (tsub_add_tsub_cancel hf hg).symm

/-- **Local codimensions add up along closed immersions.** For closed immersions `g : Z ⟶ Y` and
`f : Y ⟶ X`, the local codimension of `Z` in `X` is the sum of those of `Y` in `X` and of `Z` in
`Y`. -/
theorem localCodim_comp_of_isClosedImmersion (g : Z ⟶ Y) (f : Y ⟶ X)
    [LocallyRingedSpace.IsClosedImmersion g.hom] [LocallyRingedSpace.IsClosedImmersion f.hom]
    (z : Z) : localCodim (g ≫ f) z = localCodim f (g.hom.base z) + localCodim g z :=
  localCodim_comp g f z (LocallyRingedSpace.IsClosedImmersion.ringKrullDim_stalk_le g.hom z)
    (LocallyRingedSpace.IsClosedImmersion.ringKrullDim_stalk_le f.hom _)

/-- **Cancellation of local codimensions.** Let `q : W ⟶ Z` be any morphism and `j : Z ⟶ X` a
morphism that does not raise the dimension of the local rings at `q(w)`. Suppose that the maximal
ideal of the local ring of `X` at `j(q(w))` has finite height, for instance because this local ring
is noetherian. If the local codimension of `q ≫ j` at `w` is the sum of `n` and that of `j` at
`q(w)`, then the local codimension of `q` at `w` is `n`. -/
theorem localCodim_eq_of_add_localCodim_eq {W : FormalScheme.{u}} {q : W ⟶ Z} {j : Z ⟶ X} {w : W}
    {n : ℕ∞} [(maximalIdeal (X.presheaf.stalk (j.hom.base (q.hom.base w)))).FiniteHeight]
    (hj : ringKrullDim (Z.presheaf.stalk (q.hom.base w)) ≤
      ringKrullDim (X.presheaf.stalk (j.hom.base (q.hom.base w))))
    (hd : n + localCodim j (q.hom.base w) = localCodim (q ≫ j) w) : localCodim q w = n := by
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    WithBot.coe_le_coe] at hj
  have htop : (maximalIdeal (X.presheaf.stalk (j.hom.base (q.hom.base w)))).height ≠ ⊤ :=
    Ideal.height_ne_top_of_isPrime
  rw [localCodim_def (q ≫ j), localCodim_def j, InducedCategory.comp_hom,
    LocallyRingedSpace.comp_base, TopCat.comp_app] at hd
  rw [localCodim_def q]
  generalize (maximalIdeal (X.presheaf.stalk (j.hom.base (q.hom.base w)))).height = a at *
  generalize (maximalIdeal (Z.presheaf.stalk (q.hom.base w))).height = b at *
  generalize (maximalIdeal (W.presheaf.stalk w)).height = c at *
  enat_to_nat <;> grind

/-- **Cancellation of local codimensions along a closed immersion.** Let `q : W ⟶ Z` be any morphism
and `j : Z ⟶ X` a closed immersion. Suppose that the maximal ideal of the local ring of `X` at
`j(q(w))` has finite height, for instance because this local ring is noetherian. If the local
codimension of `q ≫ j` at `w` is the sum of `n` and that of `j` at `q(w)`, then the local
codimension of `q` at `w` is `n`. For closed formal subschemes `Y` and `Z` of `X` with intersection
`W`, take for `n` the codimension of `Y` in `X`: if the codimension of `W` in `X` is the sum of
those of `Y` and `Z`, then that of `W` in `Z` is that of `Y` in `X`. -/
theorem localCodim_eq_of_add_localCodim_eq_of_isClosedImmersion {W : FormalScheme.{u}} {q : W ⟶ Z}
    {j : Z ⟶ X} {w : W} {n : ℕ∞} [LocallyRingedSpace.IsClosedImmersion j.hom]
    [(maximalIdeal (X.presheaf.stalk (j.hom.base (q.hom.base w)))).FiniteHeight]
    (hd : n + localCodim j (q.hom.base w) = localCodim (q ≫ j) w) : localCodim q w = n :=
  localCodim_eq_of_add_localCodim_eq
    (LocallyRingedSpace.IsClosedImmersion.ringKrullDim_stalk_le j.hom _) hd

/-- In a commuting square with vertical open immersions `j : Z' ⟶ Z` and `i : X' ⟶ X`,
the local codimension of the top arrow at `z` equals that of the bottom arrow at `j(z)`. -/
theorem localCodim_eq_of_isOpenImmersion {Z' X' : FormalScheme.{u}} (g : Z' ⟶ X') (f : Z ⟶ X)
    (j : Z' ⟶ Z) (i : X' ⟶ X)
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j)]
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map i)]
    (h : g ≫ i = j ≫ f) (z : Z') : localCodim g z = localCodim f (j.hom.base z) := by
  have hbase : i.hom.base (g.hom.base z) = f.hom.base (j.hom.base z) := by
    have hcomp : (g ≫ i).hom.base z = (j ≫ f).hom.base z :=
      congrArg (fun k : Z' ⟶ X ↦ k.hom.base z) h
    rw [InducedCategory.comp_hom, InducedCategory.comp_hom,
      LocallyRingedSpace.comp_base, LocallyRingedSpace.comp_base, TopCat.comp_app,
      TopCat.comp_app] at hcomp
    exact hcomp
  rw [localCodim_def, localCodim_def]
  congr 1
  · apply WithBot.coe_injective
    rw [maximalIdeal_height_eq_ringKrullDim, maximalIdeal_height_eq_ringKrullDim, ← hbase]
    exact (ringKrullDim_eq_of_ringEquiv (LocallyRingedSpace.IsOpenImmersion.stalkRingEquiv
      (forgetToLocallyRingedSpace.map i) (g.hom.base z))).symm
  · apply WithBot.coe_injective
    rw [maximalIdeal_height_eq_ringKrullDim, maximalIdeal_height_eq_ringKrullDim]
    exact (ringKrullDim_eq_of_ringEquiv (LocallyRingedSpace.IsOpenImmersion.stalkRingEquiv
      (forgetToLocallyRingedSpace.map j) z)).symm

end LocalCodim

/-! ### Codimension -/

section Codim

variable (f : Z ⟶ X)

theorem codim_def : codim f = ⨅ z, localCodim f z :=
  (rfl)

theorem codim_le_localCodim (z : Z) : codim f ≤ localCodim f z :=
  iInf_le _ z

variable {f} in
theorem le_codim_iff {n : ℕ∞} : n ≤ codim f ↔ ∀ z, n ≤ localCodim f z :=
  le_iInf_iff

@[simp]
theorem codim_of_isEmpty [IsEmpty Z] : codim f = ⊤ :=
  iInf_of_empty _

/-- Over a locally noetherian formal scheme, the codimension of a morphism is `⊤` exactly when its
source is empty. -/
@[simp]
theorem codim_eq_top_iff [X.IsLocallyNoetherian] : codim f = ⊤ ↔ IsEmpty Z := by
  simp only [codim_def, iInf_eq_top, isEmpty_iff]
  exact ⟨fun h z ↦ (localCodim_lt_top f z).ne (h z), fun h z ↦ (h z).elim⟩

@[simp]
theorem codim_id [Nonempty X] : codim (𝟙 X) = 0 := by
  simp [codim_def]

/-- Precomposing with a morphism `g : Z ⟶ Y` that is surjective on local rings, such as a closed
immersion, does not lower the codimension: if `Z ⊆ Y` are closed formal subschemes of `X`, then
the codimension of `Y` in `X` is at most that of `Z`. -/
theorem codim_le_codim_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (hg : ∀ z, Function.Surjective (g.hom.stalkMap z)) : codim f ≤ codim (g ≫ f) :=
  le_codim_iff.mpr fun z ↦
    (codim_le_localCodim f _).trans (localCodim_le_localCodim_comp g f z (hg z))

end Codim

/-! ### Formal spectra -/

section Spf

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]

/-- For a continuous homomorphism `φ : A →+* B` of noetherian adic rings, the local codimension of
`Spf B → Spf A` at an open prime `𝔮` of `B` is `ht (φ⁻¹ 𝔮) - ht 𝔮`. -/
@[simp]
theorem localCodim_ofSpfMap [IsNoetherianRing A] [IsNoetherianRing B] (φ : A →+* B)
    (hφ : Continuous φ) (q : Spf.carrier B) :
    localCodim (ofSpfMap φ hφ) q =
      ((q : PrimeSpectrum B).asIdeal.comap φ).height - (q : PrimeSpectrum B).asIdeal.height := by
  -- The local rings of `ofSpf A` are definitionally those of `Spf A`.
  refine localCodim_eq_sub ?_ (Spf.ringKrullDim_stalk_eq_height q)
  rw [ofSpfMap_base_apply]
  exact (Spf.ringKrullDim_stalk_eq_height (Spf.comap φ hφ q)).trans
    (by rw [Spf.coe_comap_apply, PrimeSpectrum.comap_asIdeal])

/-- For a noetherian adic ring `A` and an ideal `𝔞`, the closed formal subscheme `Spf (A ⧸ 𝔞)` of
`Spf A` has codimension at least the height of `𝔞`. -/
theorem height_le_codim_ofSpfMap_quotientMk [IsNoetherianRing A] (𝔞 : Ideal A) :
    𝔞.height ≤
      codim (ofSpfMap (Ideal.Quotient.mk 𝔞) (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous) := by
  refine le_codim_iff.mpr fun (q : Spf.carrier (A ⧸ 𝔞)) ↦ ?_
  rw [localCodim_ofSpfMap (Ideal.Quotient.mk 𝔞) _ q]
  -- the open prime `q` of `A ⧸ 𝔞` is the image of the prime `p = q ∩ A ⊇ 𝔞` of `A`
  set p := (q : PrimeSpectrum (A ⧸ 𝔞)).asIdeal.comap (Ideal.Quotient.mk 𝔞)
  have hq : (q : PrimeSpectrum (A ⧸ 𝔞)).asIdeal = p.map (Ideal.Quotient.mk 𝔞) :=
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
  have h𝔞p : 𝔞 ≤ p := by
    simpa [p, Ideal.mk_ker] using Ideal.ker_le_comap (Ideal.Quotient.mk 𝔞)
      (K := (q : PrimeSpectrum (A ⧸ 𝔞)).asIdeal)
  refine ENat.le_sub_of_add_le_right Ideal.height_ne_top_of_isPrime ?_
  rw [hq]
  exact Ideal.height_add_height_map_quotientMk_le h𝔞p

/-- **The codimension formula on a Cohen–Macaulay formal spectrum.** For a Cohen–Macaulay adic ring
`A` and an ideal `𝔞`, the closed formal subscheme `Spf (A ⧸ 𝔞)` of `Spf A` has codimension the
height of `𝔞`, the codimension of `V(𝔞)` in `Spec A`. -/
@[simp]
theorem codim_ofSpfMap_quotientMk [Ring.IsCohenMacaulay A] (𝔞 : Ideal A) :
    codim (ofSpfMap (Ideal.Quotient.mk 𝔞) (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous) =
      𝔞.height := by
  refine le_antisymm ?_ (height_le_codim_ofSpfMap_quotientMk 𝔞)
  rw [← Ideal.iInf_isMaximal_height_sub_height_map_quotientMk 𝔞]
  refine le_iInf₂ fun m hm ↦ le_iInf fun h𝔞m ↦ ?_
  have : (m.map (Ideal.Quotient.mk 𝔞)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (Ideal.mk_ker.trans_le h𝔞m)
  refine (codim_le_localCodim
    (ofSpfMap (Ideal.Quotient.mk 𝔞) (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous)
    (Spf.pointOfIsMaximal (m.map (Ideal.Quotient.mk 𝔞)))).trans ?_
  rw [localCodim_ofSpfMap, Spf.pointOfIsMaximal_asIdeal, Ideal.comap_map_mk h𝔞m]

end Spf

end TauCeti.FormalScheme
