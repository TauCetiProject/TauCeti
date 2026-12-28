/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.Scheme.Induction

/-!
# Families of coherent sheaves with acyclic fibres

Let `f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `M` a coherent sheaf on
`X` that is flat over `S`. Say that `M` is acyclic on the fibre over `s` if all the cohomology of
`M` on `X_s` vanishes. We compare this with the vanishing of the cohomology of `M` over opens
of the base:

* `AlgebraicGeometry.Scheme.Hom.subsingleton_cohomologyOn_preimage_of_isAffineOpen`: if the
  cohomology of `M` in degree `n` vanishes on the fibres over an affine open `U`, then
  `Hⁿ(f⁻¹ U, M) = 0`;
* `AlgebraicGeometry.Scheme.Hom.subsingleton_cohomologyOn_preimage`: if `M` is acyclic on the
  fibres over a quasi-compact open `W`, then `H^*(f⁻¹ W, M) = 0`;
* `AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_fiber_of_isAffineOpen`: conversely, if
  `H^*(f⁻¹ U, M) = 0` for an affine open `U`, then `M` is acyclic on the fibres over `U`;
* `AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_fiber_of_isolated`: if `H^*(X, M) = 0`,
  then `M` cannot fail to be acyclic on exactly one fibre near a closed point: if it is acyclic on
  the fibres over `U ∖ {s₀}` for a neighbourhood `U` of the closed point `s₀`, then it is acyclic on
  the fibre over `s₀`;
* `AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_fiber_of_finite`: over a Jacobson base,
  if `H^*(X, M) = 0` and `M` is acyclic on the fibres over all but finitely many closed points,
  then `M` is acyclic on every fibre.

The last statement replaces the Leray spectral sequence in the proof that an ample line bundle on
an abelian variety induces a surjection onto the translation-invariant line bundles.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5 and §8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

section Ring

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent] [CompactSpace X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- Let `X` be a quasi-compact scheme with affine diagonal over a Noetherian ring `R`, and `M` a
quasi-coherent sheaf on `X`, flat over `R`. If all the cohomology of `M` vanishes, then all the
cohomology of `M` on the fibre over every prime of `R` vanishes. -/
theorem subsingleton_cohomology_fiber_of_forall_subsingleton_cohomology
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) (h : ∀ n, Subsingleton (Cohomology M n))
    (I : Ideal R) [I.IsPrime] (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj M) n) := by
  have hfin (n : ℕ) : Module.Finite R (Cohomology M n) := inferInstance
  -- Descend from a degree in which the cohomology of every scheme affine over `X` vanishes.
  have : QuasiSeparatedSpace X := (quasiSeparatedSpace_iff_quasiSeparated X).2 ⟨inferInstance⟩
  obtain ⟨b, hb⟩ := Scheme.Modules.exists_subsingleton_cohomology_of_isAffineHom X
  suffices key : ∀ k n, b ≤ n + k → ∀ (I : Ideal R) [I.IsPrime],
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj M) n) from
    key b n (Nat.le_add_left _ _) I
  intro k
  induction k with
  | zero =>
    intro n hn I _
    have : IsAffineHom (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback _ _).flip (isAffineHom_of_isAffine _)
    exact hb (pullback.fst _ _) _ n hn
  | succ k ih =>
    intro n hn I _
    let q := pullback.snd (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))
    let : (pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
        (algebraMap R I.ResidueField)))).Over (Spec (.of I.ResidueField)) := ⟨q⟩
    have H : IsPullback (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
        (algebraMap R I.ResidueField)))) (pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
        (algebraMap R I.ResidueField))) ↘ Spec (.of I.ResidueField)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))) :=
      IsPullback.of_hasPullback _ _
    have hbij := bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber
      M hM hfin (n := n) (fun J _ ↦ ih (n + 1) (by omega) J) H
    have := h n
    have : Subsingleton (TensorProduct R I.ResidueField (Cohomology M n)) := by
      have e₀ : Cohomology M n ≃ₗ[R] PUnit.{u + 1} := 0
      exact (e₀.lTensor I.ResidueField).toEquiv.subsingleton
    exact hbij.surjective.subsingleton

end Ring

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S] (M : X.Modules)
  [M.IsFinitePresentation]
  (hM : ∀ x : X,
    letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))

omit [IsProper f] [IsLocallyNoetherian S] [M.IsFinitePresentation] in
/-- Cohomology over the inverse image of an open is the cohomology of the pullback. -/
private lemma subsingleton_cohomologyOn_preimage_iff (U : S.Opens) (n : ℕ) :
    Subsingleton (cohomologyOn M n (f ⁻¹ᵁ U)) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) n) := by
  have e := cohomologyOnOpensRangeIso (f ⁻¹ᵁ U).ι M n
  rw [Scheme.Opens.opensRange_ι] at e
  exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.trans
    (subsingleton_cohomology_congr
      ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app M) n)

/-- Let `f` be proper to a locally Noetherian scheme and `M` a coherent sheaf flat over the affine
open `U` of the base. If the degree `n` cohomology of `M` vanishes on the fibres over `U`, then
`Hⁿ(f⁻¹ U, M) = 0`. -/
theorem subsingleton_cohomologyOn_preimage_of_isAffineOpen {U : S.Opens} (hU : IsAffineOpen U)
    (hM : ∀ x : X, f x ∈ U →
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (n : ℕ)
    (h : ∀ s ∈ U, Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)) :
    Subsingleton (cohomologyOn M n (f ⁻¹ᵁ U)) := by
  rw [subsingleton_cohomologyOn_preimage_iff]
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU hM
  exact subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber _ hN hfin fun I _ ↦
    (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
      M hU n I).mp (h _ (hU.range_fromSpec.le ⟨_, rfl⟩))

/-- Let `f` be proper to a locally Noetherian scheme and `M` a coherent sheaf flat over the affine
open `U` of the base. If `H^*(f⁻¹ U, M) = 0`, then all the cohomology of `M` vanishes on the fibres
over `U`. -/
theorem subsingleton_cohomology_fiber_of_isAffineOpen {U : S.Opens} (hU : IsAffineOpen U)
    (hM : ∀ x : X, f x ∈ U →
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
    (h : ∀ n, Subsingleton (cohomologyOn M n (f ⁻¹ᵁ U))) {s : S} (hs : s ∈ U) (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) := by
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU hM
  obtain ⟨p, rfl⟩ : s ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have : p.asIdeal.IsPrime := p.isPrime
  exact (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
    M hU n p.asIdeal).mpr (subsingleton_cohomology_fiber_of_forall_subsingleton_cohomology _ hN
      (fun n ↦ (f.subsingleton_cohomologyOn_preimage_iff M U n).mp (h n)) p.asIdeal n)

/-- Let `f` be proper to a locally Noetherian scheme and `M` a coherent sheaf flat over the
quasi-compact open `W` of the base. If all the cohomology of `M` vanishes on the fibres over `W`,
then `H^*(f⁻¹ W, M) = 0`. -/
theorem subsingleton_cohomologyOn_preimage {W : S.Opens} (hW : IsCompact (W : Set S))
    (hM : ∀ x : X, f x ∈ W →
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
    (h : ∀ s ∈ W, ∀ n, Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n))
    (n : ℕ) : Subsingleton (cohomologyOn M n (f ⁻¹ᵁ W)) := by
  revert hM h n
  refine Scheme.Opens.induction_on_isCompact_isQuasiSeparated W hW (.of_quasiSeparatedSpace _)
    (fun U hU hM h n ↦ f.subsingleton_cohomologyOn_preimage_of_isAffineOpen M hU hM n
      fun s hs ↦ h s hs n) fun U V _ _ _ ihU ihV ihUV hM h n ↦ ?_
  have hU := ihU (fun x hx ↦ hM x (Or.inl hx)) fun s hs ↦ h s (Or.inl hs)
  have hV := ihV (fun x hx ↦ hM x (Or.inr hx)) fun s hs ↦ h s (Or.inr hs)
  have hUV := ihUV (fun x hx ↦ hM x (Or.inl hx.1)) fun s hs ↦ h s (Or.inl hs.1)
  -- Mayer-Vietoris for the cover of `f⁻¹ (U ⊔ V)` by `f⁻¹ U` and `f⁻¹ V`.
  rw [f.preimage_sup]
  cases n with
  | zero =>
    have := hU 0
    have := hV 0
    exact (mayerVietorisToProdLinear_zero_injective M _ _).subsingleton
  | succ n => exact subsingleton_cohomologyOn_sup_succ M n (hUV n) (hU _) (hV _)

/-- **No isolated fibre with cohomology.** Let `f` be proper to a locally Noetherian scheme, `U` an
open neighbourhood of a closed point `s₀` of the base, and `M` a coherent sheaf flat over `U` with
`H^*(X, M) = 0`. If all the cohomology of `M` vanishes on the fibres over `U ∖ {s₀}`, then all the
cohomology of `M` vanishes on the fibre over `s₀`. -/
theorem subsingleton_cohomology_fiber_of_isolated
    (hX : ∀ n, Subsingleton (Cohomology M n)) {s₀ : S} (hs₀ : IsClosed {s₀}) {U : S.Opens}
    (hsU : s₀ ∈ U)
    (hM : ∀ x : X, f x ∈ U →
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
    (h : ∀ s ∈ U, s ≠ s₀ → ∀ n,
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)) (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s₀)).obj M) n) := by
  obtain ⟨U', hU', hs₀', hle⟩ := exists_isAffineOpen_mem_and_subset hsU
  let V : S.Opens := ⟨{s₀}ᶜ, hs₀.isOpen_compl⟩
  have hcover : f ⁻¹ᵁ U' ⊔ f ⁻¹ᵁ V = ⊤ := by
    refine top_le_iff.mp fun x _ ↦ ?_
    by_cases hx : f x = s₀
    · exact Or.inl (show f x ∈ U' from hx ▸ hs₀')
    · exact Or.inr hx
  have : IsNoetherianRing Γ(S, U') := IsLocallyNoetherian.component_noetherian ⟨U', hU'⟩
  refine f.subsingleton_cohomology_fiber_of_isAffineOpen M hU' (fun x hx ↦ hM x (hle hx))
    (fun n ↦ ?_) hs₀' n
  have hinf : Subsingleton (cohomologyOn M n (f ⁻¹ᵁ U' ⊓ f ⁻¹ᵁ V)) :=
    f.subsingleton_cohomologyOn_preimage M (W := U' ⊓ V)
      ((TopologicalSpace.noetherianSpace_set_iff _).mp
        (noetherianSpace_of_isAffineOpen U' hU') _ Set.inter_subset_left)
      (fun x hx ↦ hM x (hle hx.1)) (fun s hs ↦ h s (hle hs.1) hs.2) n
  have hsup : Subsingleton (cohomologyOn M n (f ⁻¹ᵁ U' ⊔ f ⁻¹ᵁ V)) := by
    rw [hcover]
    exact (cohomologyOnTopIso M n).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  -- By Mayer-Vietoris, `Hⁿ(f⁻¹ U', M) × Hⁿ(f⁻¹ V, M)` lies between two vanishing groups.
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨z, hz⟩ := (exact_mayerVietorisToProdLinear_mayerVietorisFromProdLinear M
    (f ⁻¹ᵁ U') (f ⁻¹ᵁ V) n (x - y, 0)).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, map_zero] at hz
  exact sub_eq_zero.mp (congrArg Prod.fst hz).symm

include hM in
/-- Let `f` be proper to a locally Noetherian scheme and `M` a coherent sheaf flat over the base.
The points over whose fibres the degree `n` cohomology of `M` vanishes form an open set. -/
theorem isOpen_setOf_subsingleton_cohomology_fiber (n : ℕ) :
    IsOpen {s | Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)} := by
  convert (f.upperSemicontinuous_fiberCohomologyFinrank M hM n).isOpen_preimage 1 using 1
  ext s
  let := f.fiberOverSpecResidueField s
  have : IsProper (f.fiber s ↘ Spec (S.residueField s)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) ‹_›
  have := finite_cohomology_of_isProper (S.residueField s)
    ((Scheme.Modules.pullback (f.fiberι s)).obj M) n
  rw [Set.mem_preimage, Set.mem_Iio, Nat.lt_one_iff, fiberCohomologyFinrank_def,
    Module.finrank_zero_iff]
  rfl

/-- A set of closed points contained in a finite set is closed. -/
private lemma isClosed_of_subset_inter_closedPoints {Y : Type*} [TopologicalSpace Y] {F T : Set Y}
    (hF : F.Finite) (hT : T ⊆ F ∩ closedPoints Y) : IsClosed T := by
  rw [← Set.biUnion_of_singleton T]
  exact (hF.subset (hT.trans Set.inter_subset_left)).isClosed_biUnion
    fun s hs ↦ mem_closedPoints_iff.mp (hT hs).2

include hM in
/-- **Acyclicity is detected on closed fibres.** Let `f` be proper to a locally Noetherian Jacobson
scheme and `M` a coherent sheaf flat over the base. If the degree `n` cohomology of `M` vanishes on
the fibres over the closed points outside a finite set `F`, then it vanishes on the fibres over all
points outside `F`. -/
theorem subsingleton_cohomology_fiber_of_notMem [JacobsonSpace S] {F : Set S} (hF : F.Finite)
    {n : ℕ} (h : ∀ s ∈ closedPoints S, s ∉ F →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n))
    {s : S} (hs : s ∉ F) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) := by
  by_contra hsn
  -- The closed set of points with nonzero fibre cohomology is the closure of its closed points.
  have hcl := (f.isOpen_setOf_subsingleton_cohomology_fiber M hM n).isClosed_compl
  have hle : {s | Subsingleton (Cohomology
      ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)}ᶜ ∩ closedPoints S ⊆
      F ∩ closedPoints S := fun t ht ↦
    ⟨by_contra fun htF ↦ ht.1 (h t ht.2 htF), ht.2⟩
  exact hs (closure_minimal hle (isClosed_of_subset_inter_closedPoints hF subset_rfl)
    ((JacobsonSpace.closure_inter_closedPoints hcl).symm.le hsn)).1

include hM in
/-- **Acyclicity away from finitely many closed fibres.** Let `f` be proper to a locally
Noetherian Jacobson scheme and `M` a coherent sheaf flat over the base with `H^*(X, M) = 0`. If all
the cohomology of `M` vanishes on the fibres over all but finitely many closed points of the base,
then it vanishes on every fibre. -/
theorem subsingleton_cohomology_fiber_of_finite [JacobsonSpace S]
    (hX : ∀ n, Subsingleton (Cohomology M n)) {F : Set S} (hF : F.Finite)
    (h : ∀ s ∈ closedPoints S, s ∉ F → ∀ n,
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)) (s : S) (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) := by
  have key (s : S) (hs : s ∉ F ∩ closedPoints S) (n : ℕ) :=
    f.subsingleton_cohomology_fiber_of_notMem M hM (hF.inter_of_left (closedPoints S))
      (n := n) (fun t ht htF ↦ h t ht (fun htF' ↦ htF ⟨htF', ht⟩) n) hs
  by_cases hs : s ∈ F ∩ closedPoints S
  · refine f.subsingleton_cohomology_fiber_of_isolated M hX (mem_closedPoints_iff.mp hs.2)
      (U := ⟨((F ∩ closedPoints S) \ {s})ᶜ,
        (isClosed_of_subset_inter_closedPoints hF Set.sdiff_subset).isOpen_compl⟩)
      (fun h ↦ h.2 rfl) (fun x _ ↦ hM x) (fun t ht hts ↦ key t fun ht' ↦ ht ⟨ht', hts⟩) n
  · exact key s hs n

end AlgebraicGeometry.Scheme.Hom

/-- **Fibre cohomology at a field-valued point.** Let `Y` be the base change of a quasi-compact
quasi-separated morphism `f` along `b : Spec K ⟶ S`, for a field `K`. For a quasi-coherent sheaf `M`
on `X`, the cohomology of `M` vanishes on the fibre of `f` over the image of `b` if and only if the
cohomology of the pullback of `M` to `Y` vanishes. -/
theorem CategoryTheory.IsPullback.subsingleton_cohomology_fiber_iff_of_field
    {X Y S : Scheme.{u}} {K : Type u} [Field K] {f : X ⟶ S} [QuasiCompact f] [QuasiSeparated f]
    {g : Y ⟶ X}
    {q : Y ⟶ Spec (.of K)} {b : Spec (.of K) ⟶ S} (H : IsPullback g q f b) (M : X.Modules)
    [M.IsQuasicoherent] (n : ℕ) (x : Spec (.of K)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι (b x))).obj M) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  let : Y.Over (Spec (.of K)) := ⟨q⟩
  exact (H.subsingleton_cohomology_fiber_baseChange_iff M n x).symm.trans
    (Scheme.Modules.subsingleton_cohomology_fiber_iff_of_field (K := K) _ x n)
