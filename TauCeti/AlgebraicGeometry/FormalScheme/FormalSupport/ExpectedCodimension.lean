/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.DerivedIntersection
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.StructureSheafTensor
public import TauCeti.AlgebraicGeometry.FormalScheme.Morphisms.RegularImmersion
import Mathlib.Tactic.ENatToNat
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Regular.Tor

/-!
# Intersections of the expected codimension have no higher Tor

Let `i : Y ⟶ X` and `j : Z ⟶ X` be closed immersions into a formal scheme `X` with noetherian local
rings, for instance a locally noetherian one, and let `W = Y ∩ Z`. If `Y` is a regular immersion at
a point of `W`, then the codimension of `W` in `X` at this point is at most the sum of those of `Y`
and `Z` (`TauCeti.FormalScheme.localCodim_le_localCodim_add_localCodim`). Suppose that equality
holds at every point of `W`, so that `W` has the *expected codimension*, and that `Z` is
Cohen–Macaulay at these points. Then

* `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z) = 0` for all `n > 0`;
* `W ⟶ Z` is a regular immersion, of the same local codimensions as `Y ⟶ X`;
* the finite Tor class `∑ n, (-1)ⁿ [Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)]` is `[𝒪_W]` in `K′₀(W)`, and the same
  holds on every noetherian open of `W`. If `X` is regular of finite dimension, this says that the
  derived intersection of `Y` and `Z` has the class of `W`.

At a point `w` of `W`, let `f₁, …, f_m` be a regular sequence generating the ideal of `Y` in the
local ring `R` of `X`, and let `B` be the local ring of `Z`. The local ring of `W` is
`B ⧸ (f₁, …, f_m)`, and `W` having the expected codimension says that its dimension is `dim B - m`.
As `B` is Cohen–Macaulay, `f₁, …, f_m` is then a regular sequence in `B`, so
`Tor_n^R(R ⧸ (f₁, …, f_m), B) = 0` for `n > 0`. At the points of `X` outside `W` one of the stalks
of `i_* 𝒪_Y` and `j_* 𝒪_Z` is zero.

The Cohen–Macaulay hypothesis cannot be dropped. In `Spf k⟦x, y, z, w⟧`, the union `Z` of the planes
`V(x, y)` and `V(z, w)` is not Cohen–Macaulay, and it meets the plane `Y = V(x - z, y - w)` in a
formal subscheme of the expected codimension `4`, but `Tor₁ ≠ 0` (Serre). The codimension hypothesis
cannot be dropped either: `Tor₁` of `𝒪_Y` with itself is not zero for `Y = V(t)` in `Spf ℤ_p⟦t⟧`.

The intersection is given by a commutative square `p ≫ i = k`, `q ≫ j = k` of formal schemes over
`X`, with `k : W ⟶ X` a closed immersion whose ideal sheaf is contained in, hence equal to,
`ker i ⊔ ker j`. The expected codimension is assumed as the inequality `≤`, the other one being
automatic.

## Main definitions

* `TauCeti.FormalScheme.Coh.pullbackTorZeroPushforwardUnitIso`: on every formal scheme over `Y` and
  `Z`, the inverse image of `Tor₀(i_* 𝒪_Y, j_* 𝒪_Z)` is the structure sheaf.

## Main results

* `TauCeti.FormalScheme.localCodim_le_localCodim_add_localCodim`: the inequality for codimensions.
* `TauCeti.FormalScheme.IsRegularImmersionAt.of_localCodim_add_localCodim_le`,
  `TauCeti.FormalScheme.localCodim_eq_of_localCodim_add_localCodim_eq`: in the expected codimension,
  `Y ∩ Z ⟶ Z` is a regular immersion of the local codimension of `Y ⟶ X`.
* `TauCeti.FormalScheme.isZero_derivedTor_succ_pushforward_unit`,
  `TauCeti.FormalScheme.Coh.isZero_tor_succ_pushforward_unit`: vanishing of the higher Tor sheaves.
* `TauCeti.FormalScheme.sum_cohK0_of_pullback_tor_eq_of_tensorUnit`: if the higher Tor sheaves
  vanish, the finite Tor class is `[𝒪_W]`.
* `TauCeti.FormalScheme.derivedIntersectionClass_eq_of_tensorUnit`: in the expected codimension, the
  class of the derived intersection is `[𝒪_W]`.

The identification `i_* 𝒪_Y ⊗ j_* 𝒪_Z ≅ k_* 𝒪_W` is
`TauCeti.FormalScheme.Modules.tensorPushforwardUnitIso`.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B, Lemma B.2(i).
* [Stacks Project, Tag 062F](https://stacks.math.columbia.edu/tag/062F), for the Koszul homology of
  a regular sequence, and [Tag 02JN](https://stacks.math.columbia.edu/tag/02JN), for regular
  sequences in Cohen–Macaulay local rings.
-/

public section

universe w w₁ u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing
open RingTheory.Sequence (IsWeaklyRegular)
open AlgebraicGeometry.LocallyRingedSpace.IsClosedImmersion (isClosedEmbedding stalkMap_surjective)

namespace TauCeti.FormalScheme

open IdealSheafData

variable {X Y Z W : FormalScheme.{u}} {i : Y ⟶ X} {j : Z ⟶ X} {p : W ⟶ Y} {q : W ⟶ Z} {k : W ⟶ X}

/-! ### Equations of the intersection -/

section Codimension

variable {w : W}

/-- If the codimension of `Y ∩ Z` in `X` is the sum of those of `Y` and `Z`, then the codimension of
`Y ∩ Z` in `Z` is that of `Y` in `X`. This only depends on the dimensions of the local rings, so `W`
need not be the intersection. -/
theorem localCodim_eq_of_localCodim_add_localCodim_eq [IsClosedImmersion j]
    [IsNoetherianRing (X.presheaf.stalk (j.hom.base (q.hom.base w)))] (hq : q ≫ j = k)
    (hd : localCodim i (p.hom.base w) + localCodim j (q.hom.base w) = localCodim k w) :
    localCodim q w = localCodim i (p.hom.base w) := by
  subst hq
  have hle := ringKrullDim_le_of_surjective (j.hom.stalkMap (q.hom.base w)).hom
    (stalkMap_surjective j.hom _)
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    WithBot.coe_le_coe] at hle
  have htop : (maximalIdeal (X.presheaf.stalk (j.hom.base (q.hom.base w)))).height ≠ ⊤ :=
    Ideal.height_ne_top_of_isPrime
  rw [localCodim_def (q ≫ j), localCodim_def j, InducedCategory.comp_hom,
    LocallyRingedSpace.comp_base, TopCat.comp_app] at hd
  rw [localCodim_def q]
  generalize (maximalIdeal (X.presheaf.stalk (j.hom.base (q.hom.base w)))).height = a at *
  generalize (maximalIdeal (Z.presheaf.stalk (q.hom.base w))).height = b at *
  generalize (maximalIdeal (W.presheaf.stalk w)).height = c at *
  generalize localCodim i (p.hom.base w) = n at *
  enat_to_nat <;> grind

/-- The equations `rs` of `Y ∩ Z` in `Z` lie in the maximal ideal. -/
private theorem mem_maximalIdeal_of_ofList_eq_ker {rs : List (Z.presheaf.stalk (q.hom.base w))}
    (h : Ideal.ofList rs = RingHom.ker (q.hom.stalkMap w).hom) :
    ∀ r ∈ rs, r ∈ maximalIdeal (Z.presheaf.stalk (q.hom.base w)) := fun _ hr ↦
  le_maximalIdeal (RingHom.ker_ne_top _) (h.le (Ideal.subset_span hr))

variable [IsClosedImmersion j] [IsClosedImmersion k] (hq : q ≫ j = k)

include hq

/-- The morphism `Y ∩ Z ⟶ Z` is surjective on local rings. -/
private theorem stalkMap_surjective_of_comp_eq (w : W) :
    Function.Surjective (q.hom.stalkMap w).hom := by
  subst hq
  have : IsClosedImmersion q := .of_comp q j
  exact stalkMap_surjective q.hom w

/-- The codimension of `Y ∩ Z` in `X` is the sum of those of `Z` in `X` and of `Y ∩ Z` in `Z`. -/
private theorem localCodim_eq_add :
    localCodim k w = localCodim j (q.hom.base w) + localCodim q w := by
  have h := ringKrullDim_le_of_surjective _ (stalkMap_surjective_of_comp_eq hq w)
  subst hq
  exact localCodim_comp q j w h
    (ringKrullDim_le_of_surjective (j.hom.stalkMap (q.hom.base w)).hom
      (stalkMap_surjective j.hom _))

end Codimension

section Local

variable [∀ x : X, IsNoetherianRing (X.presheaf.stalk x)] [IsClosedImmersion i]
  [IsClosedImmersion j] [IsClosedImmersion k]
  (hp : p ≫ i = k) (hq : q ≫ j = k) (hW : ker k ≤ ker i ⊔ ker j) {w : W}

include hp hq hW

/-- **Equations of `Y ∩ Z` in `Z`.** If `Y` is a regular immersion at the point `p(w)`, its ideal in
`X` at this point is generated by a regular sequence of length the local codimension of `Y`, whose
image in `𝒪_{Z,q(w)}` generates the ideal of `Y ∩ Z` in `Z`. -/
private theorem exists_isRegular_ker_stalkMap (hi : IsRegularImmersionAt i (p.hom.base w)) :
    ∃ rs : List (X.presheaf.stalk (j.hom.base (q.hom.base w))),
      RingTheory.Sequence.IsRegular (X.presheaf.stalk (j.hom.base (q.hom.base w))) rs ∧
      Ideal.ofList rs = (ker i).stalkIdeal (R := X.sheaf) (j.hom.base (q.hom.base w)) ∧
      localCodim i (p.hom.base w) = rs.length ∧
      Ideal.ofList (rs.map (j.hom.stalkMap (q.hom.base w)).hom) =
        RingHom.ker (q.hom.stalkMap w).hom := by
  have hx : i.hom.base (p.hom.base w) = j.hom.base (q.hom.base w) :=
    congrArg (fun f : W ⟶ X ↦ f.hom.base w) (hp.trans hq.symm)
  obtain ⟨rs, hrs, hker, hlen⟩ :=
    hi.exists_isRegular_ofList_eq_stalkIdeal_ker (isClosedEmbedding i.hom).isInducing hx
  refine ⟨rs, hrs, hker, hlen, ?_⟩
  have hsup : ker k = ker i ⊔ ker j :=
    hW.antisymm (sup_le (hp ▸ ker_le_ker_comp p i) (hq ▸ ker_le_ker_comp q j))
  -- the kernel of `𝒪_{X,x} → 𝒪_{Z,q(w)} → 𝒪_{W,w}` is generated by those of `Y` and of `Z`
  have hk : RingHom.ker ((q.hom.stalkMap w).hom.comp (j.hom.stalkMap (q.hom.base w)).hom) =
      Ideal.ofList rs ⊔ RingHom.ker (j.hom.stalkMap (q.hom.base w)).hom := by
    subst hq
    rw [hker, ← stalkIdeal_ker (isClosedEmbedding j.hom).isInducing,
      ← SheafOfModules.Submodule.stalkIdeal_sup, ← hsup]
    refine Eq.trans ?_
      (stalkIdeal_ker (f := q ≫ j) (isClosedEmbedding (q ≫ j).hom).isInducing w).symm
    exact congrArg (fun f ↦ RingHom.ker (CommRingCat.Hom.hom f))
      (LocallyRingedSpace.stalkMap_comp q.hom j.hom w).symm
  rw [← Ideal.map_comap_of_surjective _ (stalkMap_surjective j.hom (q.hom.base w))
    (RingHom.ker (q.hom.stalkMap w).hom), RingHom.comap_ker, hk, Ideal.map_sup,
    (Ideal.map_eq_bot_iff_le_ker _).2 le_rfl, sup_bot_eq, Ideal.map_ofList]

/-- **The codimension of an intersection.** If `Y` is a regular immersion at a point of `Y ∩ Z`, the
codimension of `Y ∩ Z` in `X` at this point is at most the sum of those of `Y` and `Z`: the ideal of
`Y ∩ Z` in `Z` is generated by as many elements as the codimension of `Y`. -/
theorem localCodim_le_localCodim_add_localCodim (hi : IsRegularImmersionAt i (p.hom.base w)) :
    localCodim k w ≤ localCodim i (p.hom.base w) + localCodim j (q.hom.base w) := by
  obtain ⟨rs, -, -, hlen, hker⟩ := exists_isRegular_ker_stalkMap hp hq hW hi
  have : IsNoetherianRing (Z.presheaf.stalk (q.hom.base w)) :=
    isNoetherianRing_of_surjective _ _ (j.hom.stalkMap (q.hom.base w)).hom
      (stalkMap_surjective j.hom _)
  have hle := Module.supportDim_le_supportDim_quotient_add_length
    (M := Z.presheaf.stalk (q.hom.base w)) _ (mem_maximalIdeal_of_ofList_eq_ker hker)
  rw [Module.supportDim_self_eq_ringKrullDim, smul_eq_mul, Ideal.mul_top,
    Module.supportDim_quotient_eq_ringKrullDim, hker, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (stalkMap_surjective_of_comp_eq hq w)),
    List.length_map, ← maximalIdeal_height_eq_ringKrullDim,
    ← maximalIdeal_height_eq_ringKrullDim] at hle
  rw [localCodim_eq_add hq, add_comm (localCodim i _), hlen, localCodim_def q]
  gcongr
  rw [tsub_le_iff_left]
  exact_mod_cast hle

/-- **Expected codimension gives regular equations.** Let `Y` be a regular immersion at a point of
`Y ∩ Z` and `Z` Cohen–Macaulay there. If the codimension of `Y ∩ Z` is at least the sum of those of
`Y` and `Z`, the equations of `Y` form a regular sequence in the local ring of `Z`. -/
private theorem exists_isRegular_map_stalkMap
    [Ring.IsCohenMacaulay (Z.presheaf.stalk (q.hom.base w))]
    (hi : IsRegularImmersionAt i (p.hom.base w))
    (hd : localCodim i (p.hom.base w) + localCodim j (q.hom.base w) ≤ localCodim k w) :
    ∃ rs : List (X.presheaf.stalk (j.hom.base (q.hom.base w))),
      RingTheory.Sequence.IsRegular (X.presheaf.stalk (j.hom.base (q.hom.base w))) rs ∧
      Ideal.ofList rs = (ker i).stalkIdeal (R := X.sheaf) (j.hom.base (q.hom.base w)) ∧
      localCodim i (p.hom.base w) = rs.length ∧
      Ideal.ofList (rs.map (j.hom.stalkMap (q.hom.base w)).hom) =
        RingHom.ker (q.hom.stalkMap w).hom ∧
      RingTheory.Sequence.IsRegular (Z.presheaf.stalk (q.hom.base w))
        (rs.map (j.hom.stalkMap (q.hom.base w)).hom) := by
  obtain ⟨rs, hrs, hrs', hlen, hker⟩ := exists_isRegular_ker_stalkMap hp hq hW hi
  refine ⟨rs, hrs, hrs', hlen, hker, ?_⟩
  have hsurj := stalkMap_surjective_of_comp_eq hq w
  refine (Ring.isCohenMacaulay_iff_of_isLocalRing.1
    inferInstance).isRegular_of_ringKrullDim_quotient_add_length_le _
      (mem_maximalIdeal_of_ofList_eq_ker hker) ?_
  rw [localCodim_eq_add hq, add_comm, hlen,
    (ENat.addLECancellable_of_ne_top (localCodim_lt_top j _).ne).add_le_add_iff_left] at hd
  rw [hker, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj),
    List.length_map, add_comm, ← coe_localCodim_add_ringKrullDim_stalk q w
      (ringKrullDim_le_of_surjective _ hsurj)]
  gcongr
  exact_mod_cast hd

/-- **Regular immersions in the expected codimension.** Let `Y` be a regular immersion at a point of
`Y ∩ Z` and `Z` Cohen–Macaulay there. If the codimension of `Y ∩ Z` in `X` at this point is the sum
of those of `Y` and `Z`, then `Y ∩ Z ⟶ Z` is a regular immersion there. Only the inequality `≤` has
to be assumed, by `TauCeti.FormalScheme.localCodim_le_localCodim_add_localCodim`. -/
theorem IsRegularImmersionAt.of_localCodim_add_localCodim_le
    [Ring.IsCohenMacaulay (Z.presheaf.stalk (q.hom.base w))]
    (hi : IsRegularImmersionAt i (p.hom.base w))
    (hd : localCodim i (p.hom.base w) + localCodim j (q.hom.base w) ≤ localCodim k w) :
    IsRegularImmersionAt q w := by
  obtain ⟨rs, -, -, -, hker, hrs⟩ := exists_isRegular_map_stalkMap hp hq hW hi hd
  exact isRegularImmersionAt_iff.2 ⟨stalkMap_surjective_of_comp_eq hq w, _, hrs, hker⟩

end Local

/-! ### Vanishing of the higher Tor sheaves -/

section Tor

variable [IsClosedImmersion i] [IsClosedImmersion j] [HasDerivedCategory.{w} X.Modules]

/-- The Tor sheaves of `i_* 𝒪_Y` and `j_* 𝒪_Z` vanish if at every point `x` of `X` the Tor modules
of `𝒪_{X,x} ⧸ I_x` and `𝒪_{X,x} ⧸ J_x` do, for the ideal sheaves `I` and `J` of `Y` and `Z`. -/
private theorem isZero_derivedTor_of_forall_isZero_Tor {n : ℕ}
    (h : ∀ x, IsZero (((Tor (ModuleCat.{u} (X.presheaf.stalk x)) n).obj
      (.of _ (X.presheaf.stalk x ⧸ (ker i).stalkIdeal (R := X.sheaf) x))).obj
        (.of _ (X.presheaf.stalk x ⧸ (ker j).stalkIdeal (R := X.sheaf) x)))) :
    IsZero (((derivedTor X.Modules n).obj ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
      ((Modules.pushforward j).obj (𝟙_ Z.Modules))) :=
  (SheafOfModules.isZero_derivedTor_iff_forall_isZero_Tor_stalkFunctor (R := X.sheaf) _ _).2
    fun x ↦ (h x).of_iso
      (((Tor _ n).mapIso (Modules.stalkPushforwardUnitEquiv i x).symm.toModuleIso).app _ ≪≫
        ((Tor _ n).obj _).mapIso (Modules.stalkPushforwardUnitEquiv j x).symm.toModuleIso)

variable [IsClosedImmersion k] [∀ x : X, IsNoetherianRing (X.presheaf.stalk x)]
  [∀ w, Ring.IsCohenMacaulay (Z.presheaf.stalk (q.hom.base w))] (hp : p ≫ i = k) (hq : q ≫ j = k)
  (hW : ker k ≤ ker i ⊔ ker j) (hi : ∀ w, IsRegularImmersionAt i (p.hom.base w))
  (hd : ∀ w, localCodim i (p.hom.base w) + localCodim j (q.hom.base w) ≤ localCodim k w)

include hp hq hW hi hd

/-- **Tor vanishing in the expected codimension.** Let `Y` and `Z` be closed formal subschemes, with
intersection `W`, of a formal scheme `X` with noetherian local rings, for instance a locally
noetherian one. Suppose that at every point of `W` the formal subscheme `Z` is Cohen–Macaulay, `Y`
is a regular immersion, and the codimension of `W` in `X` is the sum of those of `Y` and `Z`. Then
`Tor_n(i_* 𝒪_Y, j_* 𝒪_Z) = 0` for all `n > 0`. Only the inequality `≤` has to be assumed, by
`TauCeti.FormalScheme.localCodim_le_localCodim_add_localCodim`. -/
theorem isZero_derivedTor_succ_pushforward_unit (n : ℕ) :
    IsZero (((derivedTor X.Modules (n + 1)).obj ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
      ((Modules.pushforward j).obj (𝟙_ Z.Modules))) := by
  refine isZero_derivedTor_of_forall_isZero_Tor fun x ↦ ?_
  by_cases hx : x ∈ Set.range k.hom.base
  · -- at a point of `W`, the equations of `Y` are regular on `𝒪_X` and on `𝒪_Z`
    obtain ⟨w, hw⟩ := hx
    obtain rfl : j.hom.base (q.hom.base w) = x :=
      (congrArg (fun f : W ⟶ X ↦ f.hom.base w) hq).trans hw
    obtain ⟨rs, hrs, hrs', -, -, hreg⟩ := exists_isRegular_map_stalkMap hp hq hW (hi w) (hd w)
    rw [← hrs', stalkIdeal_ker (isClosedEmbedding j.hom).isInducing]
    refine ModuleCat.isZero_Tor_succ_quotient_ofList hrs.toIsWeaklyRegular ?_ n
    let e := RingHom.quotientKerEquivOfSurjective (stalkMap_surjective j.hom (q.hom.base w))
    refine (e.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun r _ t ↦ ?_))).2 hreg.toIsWeaklyRegular
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact map_mul (j.hom.stalkMap (q.hom.base w)).hom r t
  · -- away from `W`, one of the two stalks vanishes, as the local ring is local
    have htop : (ker i).stalkIdeal (R := X.sheaf) x ⊔ (ker j).stalkIdeal (R := X.sheaf) x = ⊤ := by
      rw [← SheafOfModules.Submodule.stalkIdeal_sup, eq_top_iff,
        ← stalkIdeal_ker_eq_top k ((isClosedEmbedding k.hom).isClosed_range.closure_eq.symm ▸ hx)]
      exact SheafOfModules.Submodule.stalkIdeal_mono hW x
    obtain h | h : (ker i).stalkIdeal (R := X.sheaf) x = ⊤ ∨
        (ker j).stalkIdeal (R := X.sheaf) x = ⊤ := by
      -- the stalks of `X.sheaf` are by definition those of `X.presheaf`
      have : IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat.{u}) X.sheaf.obj x) :=
        inferInstanceAs (IsLocalRing (X.presheaf.stalk x))
      by_contra! h
      exact (sup_le (le_maximalIdeal h.1) (le_maximalIdeal h.2)).not_gt
        (htop ▸ (maximalIdeal.isMaximal _).ne_top.lt_top)
    · have := Ideal.Quotient.subsingleton_iff.2 h
      exact ModuleCat.isZero_Tor_succ_of_flat _ _ n
    · have := Ideal.Quotient.subsingleton_iff.2 h
      exact Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)

/-- **Tor vanishing in the expected codimension**, for the Tor bifunctor of coherent modules. -/
theorem Coh.isZero_tor_succ_pushforward_unit [X.sheaf.IsCoherentRing] (n : ℕ) :
    IsZero (((Coh.tor X (n + 1)).obj ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj
      ((Coh.pushforward j).obj (𝟙_ Z.Coh))) :=
  Coh.isZero_tor_of_isZero_derivedTor
    (isZero_derivedTor_succ_pushforward_unit hp hq hW hi hd n)

end Tor

/-! ### The class of the intersection -/

section Class

variable [IsClosedImmersion i] [IsClosedImmersion j] [HasDerivedCategory.{w} X.Modules]
  (hp : p ≫ i = k) (hq : q ≫ j = k)

/-- On every formal scheme `W` over `Y` and `Z`, the inverse image of `Tor₀(i_* 𝒪_Y, j_* 𝒪_Z)` is
the structure sheaf of `W`. -/
noncomputable def Coh.pullbackTorZeroPushforwardUnitIso [X.sheaf.IsCoherentRing] :
    (Coh.pullback k).obj (((Coh.tor X 0).obj ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj
      ((Coh.pushforward j).obj (𝟙_ Z.Coh))) ≅ 𝟙_ W.Coh :=
  (Coh.pullback k).mapIso (((Coh.torZeroIso X).app _).app _) ≪≫
    (ObjectProperty.isoMk _ (Modules.pullbackTensorPushforwardUnitIso hp hq) :
      (Coh.pullback k).obj
        ((Coh.pushforward i).obj (𝟙_ Y.Coh) ⊗ (Coh.pushforward j).obj (𝟙_ Z.Coh)) ≅ 𝟙_ W.Coh)

/-- The isomorphism `k^* Tor₀(i_* 𝒪_Y, j_* 𝒪_Z) ≅ 𝒪_W` is the inverse image of
`Tor₀(i_* 𝒪_Y, j_* 𝒪_Z) ≅ i_* 𝒪_Y ⊗ j_* 𝒪_Z`, followed by the isomorphism of the inverse image of
this tensor product with `𝒪_W`. -/
theorem Coh.pullbackTorZeroPushforwardUnitIso_hom_hom [X.sheaf.IsCoherentRing] :
    (Coh.pullbackTorZeroPushforwardUnitIso hp hq).hom.hom =
      (Modules.pullback k).map (((derivedTorZeroHom X.Modules).app
        ((Modules.pushforward i).obj (𝟙_ Y.Modules))).app
          ((Modules.pushforward j).obj (𝟙_ Z.Modules))) ≫
        (Modules.pullbackTensorPushforwardUnitIso hp hq).hom :=
  congrArg (fun f ↦ (Modules.pullback k).map f ≫ _) (Coh.torZeroIso_hom_app_app_hom _ _)

include hp hq in
/-- **The Tor class without higher Tor.** Let `W` be a locally noetherian formal scheme over `Y` and
`Z`, for instance an open formal subscheme of `Y ∩ Z`. If `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z) = 0` for all
`n > 0`, then the finite Tor class `∑ n ∈ s, (-1)ⁿ [Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)]`, restricted to `W`, is
`[𝒪_W]` in `K′₀(W)`, for every finite set `s` of degrees containing `0`. No finiteness of the
dimension of `X` is needed. -/
theorem sum_cohK0_of_pullback_tor_eq_of_tensorUnit [X.sheaf.IsCoherentRing] [W.IsLocallyNoetherian]
    [EssentiallySmall.{w₁} W.Coh]
    (hTor : ∀ n, IsZero (((derivedTor X.Modules (n + 1)).obj
      ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
        ((Modules.pushforward j).obj (𝟙_ Z.Modules))))
    {s : Finset ℕ} (hs : 0 ∈ s) :
    ∑ n ∈ s, (-1 : ℤ) ^ n • (.of ((Coh.pullback k).obj (((Coh.tor X n).obj
      ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj ((Coh.pushforward j).obj (𝟙_ Z.Coh)))) : CohK0 W) =
      .of (𝟙_ W.Coh) := by
  rw [Finset.sum_eq_single_of_mem 0 hs fun n _ hn ↦ ?_, pow_zero, one_smul,
    AbelianK0.of_congr (Coh.pullbackTorZeroPushforwardUnitIso hp hq)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have h0 : IsZero (((Coh.tor X (n + 1)).obj ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj
      ((Coh.pushforward j).obj (𝟙_ Z.Coh))) := Coh.isZero_tor_of_isZero_derivedTor (hTor n)
  rw [AbelianK0.of_eq_zero_of_isZero ((Coh.pullback k).map_isZero h0), smul_zero]

variable [X.sheaf.IsCoherentRing] [IsClosedImmersion k] [X.IsRegular]
  [∀ w, Ring.IsCohenMacaulay (Z.presheaf.stalk (q.hom.base w))]
  [Y.IsLocallyNoetherian] [CompactSpace Y] [Z.IsLocallyNoetherian] [CompactSpace Z]
  [W.IsLocallyNoetherian] [CompactSpace W] [EssentiallySmall.{w₁} W.Coh]

include hp hq in
/-- **The derived intersection in the expected codimension.** Let `Y` and `Z` be noetherian closed
formal subschemes of a regular formal scheme `X` of finite dimension, with intersection `W`. If at
every point of `W` the formal subscheme `Z` is Cohen–Macaulay, `Y` is a regular immersion, and the
codimension of `W` is the sum of those of `Y` and `Z`, then the class of the derived intersection of
`Y` and `Z` is `[𝒪_W]`. -/
theorem derivedIntersectionClass_eq_of_tensorUnit (hX : X.dim < ⊤) (hW : ker k ≤ ker i ⊔ ker j)
    (hi : ∀ w, IsRegularImmersionAt i (p.hom.base w))
    (hd : ∀ w, localCodim i (p.hom.base w) + localCodim j (q.hom.base w) ≤ localCodim k w) :
    derivedIntersectionClass hX i j k hW = (.of (𝟙_ W.Coh) : CohK0 W) := by
  have hTor := isZero_derivedTor_succ_pushforward_unit hp hq hW hi hd
  rw [derivedIntersectionClass_eq_sum hX i j k hW (s := {0}) fun n hn ↦ ?_]
  · exact sum_cohK0_of_pullback_tor_eq_of_tensorUnit hp hq hTor (Finset.mem_singleton_self 0)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Finset.notMem_singleton.1 hn)
    exact hTor n

end Class

end TauCeti.FormalScheme
