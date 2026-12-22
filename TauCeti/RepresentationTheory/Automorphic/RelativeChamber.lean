/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Base.Projection
public import TauCeti.RepresentationTheory.Automorphic.Regularization
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Opposite

/-!
# Arthur families on relative chambers

Project the coroot span along the normal space of a Weyl chamber face. The faces
with this normal space index the relative chambers. In each one, choose any ambient
base presenting the face and use the images of its free simple coroots.

* `RootPairing.exists_projected_isCorootFamily_iff` constructs a single wall pairing
  for all families. Only smoothness and equality on the hyperplanes of shared facets
  need to be checked. The projected coroots need not form a root system.
* `TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_projectedBasis_eq` shows that
  the regularized sum is independent of these presentations, including at zero.
  This holds for any finite family of real bases since only the positive rays matter.

For Levi descent these are the chambers for the family on the smaller parameter
space. The members remain functions on the full imaginary dual, so they can still
depend on the central directions.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemmas 17.1 and 17.4–17.5, pp. 93–99.
-/

public section

open MeasureTheory Module TauCeti.ArthurFamily
open scoped ContDiff

variable {M E : Type*} [AddCommGroup M] [Module ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Submodule ℝ E}

section RootPairing

variable {ι N : Type*} [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
  [Fintype P.Base] [∀ b : P.Base, DecidableEq b.support]
  {f : P.corootSpan ℝ →ₗ[ℝ] V} (hf : Function.Surjective f)

local notation "B" => RootPairing.Base.corootSpanBasis (P := P)
local notation "𝒟" => Basis.dualFacesOfNormal B (LinearMap.ker f)
local notation "C" => Basis.projectedBasis B hf

/-- The geometric adjacency test for relative chambers. The wall permutation is
independent of the values and target of the family. When the kernel is a face
normal space, the projected chambers cover the relative dual. For other kernels
the index set is empty. -/
theorem RootPairing.exists_projected_isCorootFamily_iff
    (r : ∀ D : 𝒟, Basis.DualFaceFiber B D.val) :
    ∃ τ : Equiv.Perm (Σ D : 𝒟, ↥(r D).val.2), Function.Involutive τ ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : 𝒟 → StrongDual ℝ E → F),
        IsCorootFamily (C r) τ c ↔
          (∀ D, ContDiff ℝ ∞ (c D)) ∧
          ∀ D D' i j, (C r D).dualFacet i = (C r D').dualFacet j →
            ∀ x : StrongDual ℝ E, x (C r D i) = 0 → c D' x = c D x := by
  cases isEmpty_or_nonempty ↥𝒟 with
  | inl h =>
    refine ⟨1, fun _ ↦ rfl, fun c ↦ ⟨fun hc ↦ ⟨hc.smooth, fun D ↦ isEmptyElim D⟩,
      fun hc ↦ ⟨fun u ↦ rfl, fun u ↦ isEmptyElim u, hc.1, fun u ↦ isEmptyElim u⟩⟩⟩
  | inr h =>
    obtain ⟨D⟩ := h
    have : Nonempty P.Base := ⟨(r D).val.1⟩
    have hker := Basis.normal_mem_dualFaceNormals B (D := D.val) ⟨r D⟩
    rw [((Basis.mem_dualFacesOfNormal B _).mp D.property).2] at hker
    have hs (p q : P.Base) (j : q.support) :
        (∀ i, 0 ≤ (B p).repr (B q j) i) ∨ ∀ i, (B p).repr (B q j) i ≤ 0 := by
      rw [q.corootSpanBasis_apply]
      exact p.repr_corootSpanMem_sign j
    obtain ⟨τ, hτ, hn, he⟩ := Basis.exists_dualFacet_involution (C r)
      (fun D D' j ↦ Basis.projectedBasis_repr_sign B hf r D D' j (hs _ _ j.val))
      (Basis.exists_forall_nonneg_projectedBasis B hf r hker (fun p q j _ ↦ hs p q j)
        (fun x ↦ P.exists_forall_nonneg_corootSpanBasis (x.comp f)))
      (Basis.pairwise_disjoint_open_projectedBasis B hf r (fun _ _ _ q _ ↦ hs _ q))
    refine ⟨τ, hτ, ?_⟩
    intro F _ _ c
    constructor
    · intro hc
      refine ⟨hc.smooth, fun p q i j hij x hx ↦ ?_⟩
      rcases (he ⟨p, i⟩ ⟨q, j⟩).mp hij with h | h
      · exact congrArg (fun u ↦ c u.1 x) h
      exact (congrArg (fun u ↦ c u.1 x) h).trans (hc.wall ⟨p, i⟩ x hx)
    · rintro ⟨hsmooth, hw⟩
      have hfct u := (he u (τ u)).mpr (Or.inr rfl)
      exact ⟨hfct, hn, hsmooth, fun u ↦ hw _ _ _ _ (hfct u)⟩

end RootPairing

variable {P F : Type*} {J : P → Type*} [Fintype P] [∀ p, Fintype (J p)] [∀ p, DecidableEq (J p)]
  {b : ∀ p, Basis (J p) ℝ M} {f : M →ₗ[ℝ] V} {hf : Function.Surjective f}

local notation "𝒟" => Basis.dualFacesOfNormal b (LinearMap.ker f)
local notation "C" => Basis.projectedBasis b hf

/-- The same family indexed by geometric faces has the same regularized sum for
any two choices of presenting bases and wall pairings. -/
theorem TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_projectedBasis_eq
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r s : ∀ D : 𝒟, Basis.DualFaceFiber b D.val}
    {τ : Equiv.Perm (Σ D : 𝒟, ↥(r D).val.2)} {σ : Equiv.Perm (Σ D : 𝒟, ↥(s D).val.2)}
    {c : 𝒟 → StrongDual ℝ E → F} (h : IsCorootFamily (C r) τ c) (h' : IsCorootFamily (C s) σ c)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    h.regularizedSum μ = h'.regularizedSum μ := by
  have hface (D : 𝒟) : (C r D).dualFace ∅ = (C s D).dualFace ∅ := by
    ext x
    simp only [Basis.mem_dualFace_iff, Set.forall_mem_empty, true_and,
      Basis.forall_nonneg_projectedBasis_iff]
  choose e he using fun D ↦
    (C r D).exists_equiv_apply_eq_smul_of_dualFace_empty_eq (C s D) (hface D)
  refine h.regularizedSum_eq_of_sameRay μ h' e fun D i ↦ ?_
  rw [(he D i).2]
  exact SameRay.sameRay_pos_smul_right _ (he D i).1
