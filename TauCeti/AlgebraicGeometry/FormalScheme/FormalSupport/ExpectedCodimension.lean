/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.DerivedIntersection
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.StructureSheafTensor
public import TauCeti.AlgebraicGeometry.FormalScheme.Morphisms.RegularImmersion
import TauCeti.RingTheory.Regular.Tor

/-!
# Intersections of the expected codimension have no higher Tor

Let `i : Y ⟶ X` and `j : Z ⟶ X` be closed immersions of formal schemes, and let `W = Y ∩ Z`. Suppose
that the local rings of `X` at the points of `W` are noetherian, for instance that `X` is locally
noetherian. If `Y` is a regular immersion at a point of `W`, then the codimension of `W` in `X` at
this point is at most the sum of those of `Y` and `Z`
(`TauCeti.FormalScheme.localCodim_le_localCodim_add_localCodim`). Suppose that equality holds at
every point of `W`, so that `W` has the *expected codimension*, and that `Z` is Cohen–Macaulay at
these points. Then

* `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z) = 0` for all `n > 0`;
* `W ⟶ Z` is a regular immersion, of the same local codimensions as `Y ⟶ X`;
* if moreover the structure sheaf of `X` is coherent and `W` is locally noetherian, for instance if
  `X` is locally noetherian, the finite Tor class `∑ n, (-1)ⁿ [Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)]` is `[𝒪_W]`
  in `K′₀(W)`, and the same holds on every locally noetherian open of `W`. If `X` is regular of
  finite dimension, this says that the derived intersection of `Y` and `Z` has the class of `W`.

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
automatic. The results on coherent Tor sheaves and on classes assume that the structure sheaf of `X`
is coherent, and that the ideal sheaves of `Y` and `Z` are of finite type, so that `i_* 𝒪_Y` and
`j_* 𝒪_Z` are coherent; the vanishing of the Tor sheaves needs neither.

## Main definitions

* `TauCeti.FormalScheme.Modules.stalkDerivedTorPushforwardUnitIso`: the stalks of the sheaves
  `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)`.
* `TauCeti.FormalScheme.Coh.pullbackTorZeroPushforwardUnitIso`: for `𝒪_X` coherent, on every formal
  scheme over `Y` and `Z`, the inverse image of `Tor₀(i_* 𝒪_Y, j_* 𝒪_Z)` is the structure sheaf.

## Main results

* `TauCeti.FormalScheme.isZero_derivedTor_succ_pushforward_unit`,
  `TauCeti.FormalScheme.Coh.isZero_tor_succ_pushforward_unit`: vanishing of the higher Tor sheaves.
* `TauCeti.FormalScheme.sum_cohK0_of_pullback_tor_eq_of_tensorUnit`: for `𝒪_X` coherent, if the
  higher Tor sheaves vanish, the finite Tor class is `[𝒪_W]`.
* `TauCeti.FormalScheme.derivedIntersectionClass_eq_of_tensorUnit`: for `X` regular of finite
  dimension with `𝒪_X` coherent, in the expected codimension, the class of the derived intersection
  is `[𝒪_W]`.

That `W ⟶ Z` is a regular immersion of the local codimension of `Y ⟶ X` is
`TauCeti.FormalScheme.IsRegularImmersionAt.of_localCodim_add_localCodim_le` and
`TauCeti.FormalScheme.localCodim_eq_of_add_localCodim_eq_of_isClosedImmersion`. The identification
`i_* 𝒪_Y ⊗ j_* 𝒪_Z ≅ k_* 𝒪_W` is `TauCeti.FormalScheme.Modules.tensorPushforwardUnitIso`.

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
open AlgebraicGeometry.LocallyRingedSpace.IsClosedImmersion (isClosedEmbedding stalkMap_surjective)

namespace TauCeti.FormalScheme

open IdealSheafData

variable {X Y Z W : FormalScheme.{u}} {i : Y ⟶ X} {j : Z ⟶ X} {p : W ⟶ Y} {q : W ⟶ Z} {k : W ⟶ X}

/-! ### Vanishing of the higher Tor sheaves -/

section Tor

variable [LocallyRingedSpace.IsClosedImmersion i.hom] [LocallyRingedSpace.IsClosedImmersion j.hom]
  [HasDerivedCategory.{w} X.Modules]

variable (i j) in
/-- The stalk at a point `x` of `X` of the sheaf `Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)` is the module
`Tor_n(𝒪_{X,x} ⧸ I_x, 𝒪_{X,x} ⧸ J_x)`, for the ideal sheaves `I` and `J` of `Y` and `Z`. -/
noncomputable def Modules.stalkDerivedTorPushforwardUnitIso (x : X) (n : ℕ) :
    (Modules.stalkFunctor X x).obj
        (((derivedTor X.Modules n).obj ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
          ((Modules.pushforward j).obj (𝟙_ Z.Modules))) ≅
      ((Tor (ModuleCat.{u} (X.presheaf.stalk x)) n).obj
        (.of _ (X.presheaf.stalk x ⧸ (ker i).stalkIdeal (R := X.sheaf) x))).obj
          (.of _ (X.presheaf.stalk x ⧸ (ker j).stalkIdeal (R := X.sheaf) x)) :=
  (((SheafOfModules.stalkTorIso X.sheaf x n).app _).app _).symm ≪≫
    ((Tor _ n).mapIso (Modules.stalkPushforwardUnitEquiv i x).symm.toModuleIso).app _ ≪≫
      ((Tor _ n).obj _).mapIso (Modules.stalkPushforwardUnitEquiv j x).symm.toModuleIso

variable (i j) in
/-- The isomorphism `stalkDerivedTorPushforwardUnitIso` is `SheafOfModules.stalkTorIso`, followed by
the identifications `TauCeti.FormalScheme.Modules.stalkPushforwardUnitEquiv` of the stalks of
`i_* 𝒪_Y` and `j_* 𝒪_Z`. -/
theorem Modules.stalkDerivedTorPushforwardUnitIso_def (x : X) (n : ℕ) :
    Modules.stalkDerivedTorPushforwardUnitIso i j x n =
      (((SheafOfModules.stalkTorIso X.sheaf x n).app _).app _).symm ≪≫
        ((Tor _ n).mapIso (Modules.stalkPushforwardUnitEquiv i x).symm.toModuleIso).app _ ≪≫
          ((Tor _ n).obj _).mapIso (Modules.stalkPushforwardUnitEquiv j x).symm.toModuleIso :=
  (rfl)

variable [LocallyRingedSpace.IsClosedImmersion k.hom]
  [∀ w, IsNoetherianRing (X.presheaf.stalk (j.hom.base (q.hom.base w)))]
  [∀ w, Ring.IsCohenMacaulay (Z.presheaf.stalk (q.hom.base w))] (hp : p ≫ i = k) (hq : q ≫ j = k)
  (hW : ker k ≤ ker i ⊔ ker j) (hi : ∀ w, IsRegularImmersionAt i (p.hom.base w))
  (hd : ∀ w, localCodim i (p.hom.base w) + localCodim j (q.hom.base w) ≤ localCodim k w)

include hp hq hW hi hd

/-- **Tor vanishing in the expected codimension.** Let `Y` and `Z` be closed formal subschemes, with
intersection `W`, of a formal scheme `X`. Suppose that at every point of `W` the local ring of `X`
is noetherian, for instance because `X` is locally noetherian, `Z` is Cohen–Macaulay, `Y` is a
regular immersion, and the codimension of `W` in `X` is the sum of those of `Y` and `Z`. Then
`Tor_n(i_* 𝒪_Y, j_* 𝒪_Z) = 0` for all `n > 0`. Only the inequality `≤` has to be assumed, by
`TauCeti.FormalScheme.localCodim_le_localCodim_add_localCodim`. The ideal sheaves of `Y` and `Z`
need not be of finite type. -/
theorem isZero_derivedTor_succ_pushforward_unit (n : ℕ) :
    IsZero (((derivedTor X.Modules (n + 1)).obj ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
      ((Modules.pushforward j).obj (𝟙_ Z.Modules))) := by
  refine (SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj (R := X.sheaf) _).2 fun x ↦
    IsZero.of_iso ?_ (Modules.stalkDerivedTorPushforwardUnitIso i j x (n + 1))
  by_cases hx : x ∈ Set.range k.hom.base
  · -- at a point of `W`, the equations of `Y` are regular on `𝒪_X` and on `𝒪_Z`
    obtain ⟨w, hw⟩ := hx
    obtain rfl : j.hom.base (q.hom.base w) = x :=
      (congrArg (fun f : W ⟶ X ↦ f.hom.base w) hq).trans hw
    obtain ⟨rs, hrs, hrs', -, -, hreg⟩ := (hi w).exists_isRegular_map_stalkMap hp hq hW (hd w)
    rw [← hrs', stalkIdeal_ker (isClosedEmbedding j.hom).isInducing]
    refine ModuleCat.isZero_Tor_succ_quotient_ofList hrs.toIsWeaklyRegular ?_ n
    let e := RingHom.quotientKerEquivOfSurjective (stalkMap_surjective j.hom (q.hom.base w))
    refine (e.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun r _ t ↦ ?_))).2 hreg.toIsWeaklyRegular
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [smul_eq_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    simp only [e, RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, map_mul,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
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

omit [LocallyRingedSpace.IsClosedImmersion i.hom] [LocallyRingedSpace.IsClosedImmersion j.hom] in
/-- **Tor vanishing in the expected codimension**, for the Tor bifunctor of coherent modules, if the
structure sheaf of `X` is coherent. -/
theorem Coh.isZero_tor_succ_pushforward_unit [IsClosedImmersion i] [IsClosedImmersion j]
    [X.sheaf.IsCoherentRing] (n : ℕ) :
    IsZero (((Coh.tor X (n + 1)).obj ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj
      ((Coh.pushforward j).obj (𝟙_ Z.Coh))) :=
  Coh.isZero_tor_of_isZero_derivedTor
    (isZero_derivedTor_succ_pushforward_unit hp hq hW hi hd n)

end Tor

/-! ### The class of the intersection -/

section Class

variable [IsClosedImmersion i] [IsClosedImmersion j] [HasDerivedCategory.{w} X.Modules]
  (hp : p ≫ i = k) (hq : q ≫ j = k)

/-- If the structure sheaf of `X` is coherent, then on every formal scheme `W` over `Y` and `Z` the
inverse image of `Tor₀(i_* 𝒪_Y, j_* 𝒪_Z)` is the structure sheaf of `W`. -/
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
@[simp]
theorem Coh.pullbackTorZeroPushforwardUnitIso_hom_hom [X.sheaf.IsCoherentRing] :
    (Coh.pullbackTorZeroPushforwardUnitIso hp hq).hom.hom =
      (Modules.pullback k).map (((derivedTorZeroHom X.Modules).app
        ((Modules.pushforward i).obj (𝟙_ Y.Modules))).app
          ((Modules.pushforward j).obj (𝟙_ Z.Modules))) ≫
        (Modules.pullbackTensorPushforwardUnitIso hp hq).hom := by
  rw [Coh.pullbackTorZeroPushforwardUnitIso, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.mapIso_hom, Coh.pullback_map_hom, Iso.app_hom, Iso.app_hom]
  -- the direct images and the tensor product of coherent modules are by definition those of the
  -- underlying `𝒪_X`-modules, and `ObjectProperty.isoMk` does not change the isomorphism
  exact congrArg (fun f ↦ (Modules.pullback k).map f ≫ _) (Coh.torZeroIso_hom_app_app_hom _ _)

include hp hq in
/-- **The Tor class without higher Tor.** Let the structure sheaf of `X` be coherent, and let `W` be
a locally noetherian formal scheme over `Y` and `Z`, for instance an open formal subscheme of
`Y ∩ Z` if `X` is locally noetherian. Let `s` be a finite set of degrees containing `0`. If
`Tor_n(i_* 𝒪_Y, j_* 𝒪_Z) = 0` for all `n ≠ 0` in `s`, then the finite Tor class
`∑ n ∈ s, (-1)ⁿ [Tor_n(i_* 𝒪_Y, j_* 𝒪_Z)]`, restricted to `W`, is `[𝒪_W]` in `K′₀(W)`. No finiteness
of the dimension of `X` is needed. -/
theorem sum_cohK0_of_pullback_tor_eq_of_tensorUnit [X.sheaf.IsCoherentRing] [W.IsLocallyNoetherian]
    [EssentiallySmall.{w₁} W.Coh] {s : Finset ℕ} (hs : 0 ∈ s)
    (hTor : ∀ n ∈ s, n ≠ 0 → IsZero (((derivedTor X.Modules n).obj
      ((Modules.pushforward i).obj (𝟙_ Y.Modules))).obj
        ((Modules.pushforward j).obj (𝟙_ Z.Modules)))) :
    ∑ n ∈ s, (-1 : ℤ) ^ n • (.of ((Coh.pullback k).obj (((Coh.tor X n).obj
      ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj ((Coh.pushforward j).obj (𝟙_ Z.Coh)))) : CohK0 W) =
      .of (𝟙_ W.Coh) := by
  rw [Finset.sum_eq_single_of_mem 0 hs fun n hns hn ↦ ?_, pow_zero, one_smul,
    AbelianK0.of_congr (Coh.pullbackTorZeroPushforwardUnitIso hp hq)]
  have h0 : IsZero (((Coh.tor X n).obj ((Coh.pushforward i).obj (𝟙_ Y.Coh))).obj
      ((Coh.pushforward j).obj (𝟙_ Z.Coh))) := Coh.isZero_tor_of_isZero_derivedTor (hTor n hns hn)
  rw [AbelianK0.of_eq_zero_of_isZero ((Coh.pullback k).map_isZero h0), smul_zero]

variable [X.sheaf.IsCoherentRing] [IsClosedImmersion k] [X.IsRegular]
  [∀ w, Ring.IsCohenMacaulay (Z.presheaf.stalk (q.hom.base w))]
  [Y.IsLocallyNoetherian] [CompactSpace Y] [Z.IsLocallyNoetherian] [CompactSpace Z]
  [W.IsLocallyNoetherian] [CompactSpace W] [EssentiallySmall.{w₁} W.Coh]

include hp hq in
/-- **The derived intersection in the expected codimension.** Let `Y` and `Z` be noetherian closed
formal subschemes, with intersection `W`, of a regular formal scheme `X` of finite dimension whose
structure sheaf is coherent. If at every point of `W` the formal subscheme `Z` is Cohen–Macaulay,
`Y` is a regular immersion, and the codimension of `W` is the sum of those of `Y` and `Z`, then the
class of the derived intersection of `Y` and `Z` is `[𝒪_W]`. -/
theorem derivedIntersectionClass_eq_of_tensorUnit (hX : X.dim < ⊤) (hW : ker k ≤ ker i ⊔ ker j)
    (hi : ∀ w, IsRegularImmersionAt i (p.hom.base w))
    (hd : ∀ w, localCodim i (p.hom.base w) + localCodim j (q.hom.base w) ≤ localCodim k w) :
    derivedIntersectionClass hX i j k hW = (.of (𝟙_ W.Coh) : CohK0 W) := by
  have hTor := isZero_derivedTor_succ_pushforward_unit hp hq hW hi hd
  rw [derivedIntersectionClass_eq_sum hX i j k hW (s := {0}) fun n hn ↦ ?_]
  · exact sum_cohK0_of_pullback_tor_eq_of_tensorUnit hp hq (Finset.mem_singleton_self 0)
      fun n hn h0 ↦ (h0 (Finset.mem_singleton.1 hn)).elim
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Finset.notMem_singleton.1 hn)
    exact hTor n

end Class

end TauCeti.FormalScheme
