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
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.FlatHigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Induction
import TauCeti.Topology.JacobsonSpace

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
  fibres over a quasi-compact open `W`, then `H^*(f⁻¹ W, M) = 0`; over a quasi-compact
  base, `H^*(X, M) = 0` as soon as `M` is acyclic on the fibres over the closed points
  (`AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_of_forall_closedPoints`);
* `AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_fiber_of_isAffineOpen`: conversely, if
  `Hᵐ(f⁻¹ U, M) = 0` for an affine open `U` and all `m ≥ n`, then the cohomology of `M` in degree
  `n` vanishes on the fibres over `U`. This holds for every quasi-compact morphism `f` with affine
  diagonal and every quasi-coherent `M` flat over `U`;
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

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

/-- Let `f` be quasi-compact with affine diagonal and `M` a quasi-coherent sheaf flat over the
affine open `U` of the base. If `Hᵐ(f⁻¹ U, M) = 0` for all `m ≥ n`, then the degree `n` cohomology
of `M` vanishes on the fibres over `U`. -/
theorem subsingleton_cohomology_fiber_of_isAffineOpen {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [IsAffineHom (pullback.diagonal f)] (M : X.Modules) [M.IsQuasicoherent]
    {U : S.Opens} (hU : IsAffineOpen U)
    (hM : ∀ x : X, f x ∈ U →
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (n : ℕ)
    (h : ∀ m, n ≤ m → Subsingleton (cohomologyOn M m (f ⁻¹ᵁ U))) {s : S} (hs : s ∈ U) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) := by
  have : QuasiSeparated f := ⟨inferInstance⟩
  let := f.preimageOverAffineOpen hU
  have : IsAffine U.toScheme := hU
  have : CompactSpace (f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (f.isCompact_preimage hU.isCompact)
  have : IsAffineHom (pullback.diagonal (f ∣_ U)) :=
    IsAffineHom.diagonal_of_isPullback (isPullback_morphismRestrict f U).flip
  -- The restriction has affine diagonal over the affine scheme `U`, hence also absolutely.
  have := (f ∣_ U).isAffineHom_diagonal_terminal_from
  obtain ⟨p, rfl⟩ : s ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have : p.asIdeal.IsPrime := p.isPrime
  let : (pullback ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(S, U) p.asIdeal.ResidueField)))).Over (Spec (.of p.asIdeal.ResidueField)) :=
    ⟨pullback.snd _ _⟩
  exact (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
    M hU n p.asIdeal).mpr (subsingleton_cohomology_pullback_of_forall_subsingleton_cohomology
      (IsPullback.of_hasPullback _ _) _
      (fun x ↦ (M.flat_stalk_iff_flat_stalk_pullback_preimageOverAffineOpen f hU x).mp
        (hM _ x.property)) n
      fun m hm ↦ (Scheme.Modules.subsingleton_cohomologyOn_iff M (f ⁻¹ᵁ U) m).mp (h m hm))

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S] (M : X.Modules)
  [M.IsFinitePresentation]
  (hM : ∀ x : X,
    letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))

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
  rw [Scheme.Modules.subsingleton_cohomologyOn_iff]
  exact f.subsingleton_cohomology_pullback_preimage_of_isAffineOpen M hU hM n h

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
  refine f.subsingleton_cohomology_fiber_of_isAffineOpen M hU' (fun x hx ↦ hM x (hle hx)) n
    (fun n _ ↦ ?_) hs₀'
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
  rw [Set.mem_preimage, Set.mem_Iio, Nat.lt_one_iff, f.fiberCohomologyFinrank_eq_zero_iff]
  rfl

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
  exact hs (closure_minimal hle
    ((hF.inter_of_left _).isClosed_of_subset_closedPoints Set.inter_subset_right)
    ((JacobsonSpace.closure_inter_closedPoints hcl).symm.le hsn)).1

include hM in
/-- **Acyclicity from the closed fibres.** Let `f` be proper to a quasi-compact locally Noetherian
scheme and `M` a coherent sheaf flat over the base. If all the cohomology of `M` vanishes on the
fibres over the closed points, then `H^*(X, M) = 0`. -/
theorem subsingleton_cohomology_of_forall_closedPoints [CompactSpace S]
    (h : ∀ s ∈ closedPoints S, ∀ n,
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)) (n : ℕ) :
    Subsingleton (Cohomology M n) := by
  -- Every point specializes to a closed point, and vanishing on the fibres is an open condition.
  have hfib (s : S) (m : ℕ) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) m) := by
    obtain ⟨t, ht, htc⟩ := isClosed_closure.exists_closed_singleton (closure_nonempty_iff.mpr
      (Set.singleton_nonempty s))
    exact (specializes_iff_mem_closure.mpr ht).mem_open
      (f.isOpen_setOf_subsingleton_cohomology_fiber M hM m) (h t htc m)
  have : Subsingleton (cohomologyOn M n ⊤) :=
    f.subsingleton_cohomologyOn_preimage M (W := ⊤) isCompact_univ (fun x _ ↦ hM x)
      (fun s _ ↦ hfib s) n
  exact (cohomologyOnTopIso M n).addCommGroupIsoToAddEquiv.symm.toEquiv.subsingleton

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
        (((hF.inter_of_left _).subset Set.sdiff_subset).isClosed_of_subset_closedPoints
          (Set.sdiff_subset.trans Set.inter_subset_right)).isOpen_compl⟩)
      (fun h ↦ h.2 rfl) (fun x _ ↦ hM x) (fun t ht hts ↦ key t fun ht' ↦ ht ⟨ht', hts⟩) n
  · exact key s hs n

end AlgebraicGeometry.Scheme.Hom
