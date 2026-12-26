/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.FaceJets
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Hamiltonian perturbations on the pair of pants with prescribed corner jets

The perturbation data of Hamiltonian Floer theory come in families parametrized by polytopes. Over
the boundary faces of the parameter space the data are fixed in advance, with all their normal
derivatives, by the operations which the family connects; on the cylindrical ends of the domain they
are fixed by the Hamiltonians attached to the ends. Before any generic choice is made one needs a
smooth family of data satisfying both kinds of constraints.

This file constructs such families of Hamiltonian one-forms on the pair of pants `S = ℂ ∖ {0, 1}`,
with values in the functions on a σ-compact manifold `M`, in the case where the parameter space is
all of `ι → ℝ`, for a finite type `ι`, and the faces are whole coordinate hyperplanes `t i = c`. For
a finite set of such faces, let `a φ m` be the prescribed derivative of order `m` normal to the face
`φ`, and let `H t q` be the Hamiltonian of the end `q` at the parameter `t`. If the face data are
compatible to all orders where two faces meet, and on the parts `±s > 2` of the ends they are the
normal derivatives of `H_q dt_q`, then there is a smooth family of one-forms with the prescribed
derivatives at the faces and equal to `H_q dt_q` on the parts `±s ≥ 3` of the ends
(`TauCeti.Floer.exists_perturbation_hasFaceJets`).

All the data, and the hypotheses on them, concern the whole hyperplanes and all of `ι → ℝ`. Data
given only on the boundary faces of a polytope, such as a cube, first have to be extended to the
hyperplanes containing them, smoothly and compatibly; this extension is not done here.

## References

* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), Section 9, on consistent
  choices of perturbation data over families of punctured surfaces.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995).
-/

public section

open Function Set
open scoped ContDiff Manifold Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {ι E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [Fintype ι]

/-- On the part `±s ≥ 2` of an end, the normal derivatives of the pair-of-pants perturbation at a
coordinate face are those of the Hamiltonian of the end. -/
private theorem iteratedDeriv_pairOfPantsPerturbation_update [DecidableEq ι]
    {H : (ι → ℝ) → Puncture → ℝ → M → ℝ}
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ι → ℝ).prod I)) 𝓘(ℝ) ∞
      fun p : ℝ × ((ι → ℝ) × M) ↦ H p.2.1 q p.1 p.2.2) {q : Puncture} {w : ℂ}
    (hw : 2 ≤ q.endSign * (q.endCoord w).re) (m : ℕ) (t : ι → ℝ) (x : M) (i : ι) (c : ℝ) :
    iteratedDeriv m (fun s ↦ pairOfPantsPerturbation (H (update t i s)) w x) c =
      iteratedDeriv m (fun s ↦ H (update t i s) q (q.endCoord w).im x) c • q.endAngularForm w := by
  simp only [pairOfPantsPerturbation_eq_smul_endAngularForm hw]
  have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun s ↦ H (update t i s) q (q.endCoord w).im x :=
    (hHs q).comp (contMDiff_const.prodMk
      ((contDiff_update ∞ t i).contMDiff.prodMk contMDiff_const))
  exact iteratedDeriv_smul_const (h.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt _

variable [DecidableEq ι] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]
  [SigmaCompactSpace M]

/-- **Perturbation data with prescribed corner jets and prescribed ends.** Let `H t q` be
Hamiltonians of period one attached to the ends `q` of the pair of pants `S`, depending smoothly on
`t : ι → ℝ`. Let `a φ m` be smooth families of one-forms on `S` with values in functions on `M`,
prescribed as normal derivatives of order `m` at finitely many coordinate faces `φ = (i, c)`, such
that

* the prescribed derivatives are compatible to all orders where two faces meet;
* on the parts `±s > 2` of the ends, they are the normal derivatives of `H_q dt_q`.

Then there is a smooth family `K` of one-forms on `S` with values in functions on `M` which has all
the prescribed normal derivatives at the faces, and which is `H_q dt_q` on the part `±s ≥ 3` of
every end `q`, for every value of the parameters.

The parameters range over all of `ι → ℝ` and the faces are the whole hyperplanes `t i = c`: the
smoothness of `H` and of the `a φ m`, the compatibility and the agreement on the ends are assumed
there, and not only on the boundary faces of a polytope. -/
theorem exists_perturbation_hasFaceJets {Φ : Set (ι × ℝ)} (hΦ : Φ.Finite)
    {H : (ι → ℝ) → Puncture → ℝ → M → ℝ} (hH : ∀ t q, Periodic (H t q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ι → ℝ).prod I)) 𝓘(ℝ) ∞
      fun p : ℝ × ((ι → ℝ) × M) ↦ H p.2.1 q p.1 p.2.2)
    {a : ι × ℝ → ℕ → (ι → ℝ) → ℂ → M → ℂ →L[ℝ] ℝ}
    (ha : ∀ φ ∈ Φ, ∀ m t (w : ThricePuncturedSphere) x,
      ContMDiffAt (𝓘(ℝ, ι → ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞
        (fun p : (ι → ℝ) × (ℂ × M) ↦ a φ m p.1 p.2.1 p.2.2) (t, ((w : ℂ), x)))
    (hcompat : FaceJetsCompatible Φ
      fun φ m (p : (ι → ℝ) × (ThricePuncturedSphere × M)) ↦ a φ m p.1 p.2.1 p.2.2)
    (hend : ∀ φ ∈ Φ, ∀ (m : ℕ) (t : ι → ℝ) (q : Puncture) (w : ThricePuncturedSphere) (x : M),
      t φ.1 = φ.2 → 2 < q.endSign * (q.endCoord w).re →
        a φ m t w x = iteratedDeriv m (fun s ↦ H (update t φ.1 s) q (q.endCoord w).im x) φ.2 •
          q.endAngularForm w) :
    ∃ K : (ι → ℝ) → ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ t (w : ThricePuncturedSphere) x,
        ContMDiffAt (𝓘(ℝ, ι → ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) ∞
          (fun p : (ι → ℝ) × (ℂ × M) ↦ K p.1 p.2.1 p.2.2) (t, ((w : ℂ), x))) ∧
      HasFaceJets Φ (fun φ m (p : (ι → ℝ) × (ThricePuncturedSphere × M)) ↦ a φ m p.1 p.2.1 p.2.2)
        (fun p ↦ K p.1 p.2.1 p.2.2) ∧
      ∀ (t : ι → ℝ) (q : Puncture) (w : ThricePuncturedSphere) (x : M),
        3 ≤ q.endSign * (q.endCoord w).re →
          K t w x = H t q (q.endCoord w).im x • q.endAngularForm w := by
  -- The data are read on the manifold `(ι → ℝ) × (opens × M)`, through the map `e`.
  let e := opensHomeomorph
  let G : (ι → ℝ) × (opens × M) → ℂ →L[ℝ] ℝ :=
    fun p ↦ pairOfPantsPerturbation (H p.1) (e p.2.1) p.2.2
  have hval : ContMDiff (𝓘(ℝ, ι → ℝ).prod (𝓘(ℝ, ℂ).prod I)) (𝓘(ℝ, ι → ℝ).prod (𝓘(ℝ, ℂ).prod I)) ∞
      fun p : (ι → ℝ) × (opens × M) ↦ (p.1, ((e p.2.1 : ℂ), p.2.2)) := by
    simp only [e, coe_opensHomeomorph]
    exact contMDiff_fst.prodMk
      ((contMDiff_subtypeVal.comp contMDiff_snd.fst).prodMk contMDiff_snd.snd)
  have hcont (q : Puncture) : Continuous fun p : opens × M ↦
      q.endSign * (q.endCoord (e p.1 : ℂ)).re :=
    q.continuous_endSign_mul_re_endCoord.comp
      (opensHomeomorph.continuous.comp continuous_fst)
  have : SigmaCompactSpace opens :=
    have := opens.isOpen.locallyCompactSpace
    inferInstance
  obtain ⟨K, hK, hKa, hKG⟩ := (hcompat.comp_snd fun p : opens × M ↦
      (e p.1, p.2)).exists_contMDiff_hasFaceJets_eqOn (I := 𝓘(ℝ, ℂ).prod I) (g := G) hΦ
    (A := ⋃ q : Puncture, {p | 3 ≤ q.endSign * (q.endCoord (e p.1 : ℂ)).re})
    (U := ⋃ q : Puncture, {p | 2 < q.endSign * (q.endCoord (e p.1 : ℂ)).re})
    (fun φ hφ m p ↦ (ha φ hφ m p.1 (e p.2.1) p.2.2).comp p (hval p))
    (isClosed_iUnion_of_finite fun q ↦ isClosed_le continuous_const (hcont q))
    (isOpen_iUnion fun q ↦ isOpen_lt continuous_const (hcont q))
    (iUnion_mono fun q p hp ↦ lt_of_lt_of_le (by norm_num) (mem_ofPred.1 hp))
    (fun p ↦ (contMDiffAt_pairOfPantsPerturbation_family hH hHs p.1 (e p.2.1) p.2.2).comp p
      (hval p))
    fun φ hφ m t p hp ht ↦ by
      obtain ⟨q, hq⟩ := mem_iUnion.1 hp
      exact (iteratedDeriv_pairOfPantsPerturbation_update hHs (mem_ofPred.1 hq).le m t p.2 φ.1
        φ.2).trans (hend φ hφ m t q (e p.1) p.2 ht hq).symm
  -- The solution on the pair of pants is extended to `ℂ` by a retraction onto the pair of pants.
  have := Classical.decPred (· ∈ opens)
  let x₀ : opens := ⟨2, mem_opens.2 ⟨two_ne_zero, by norm_num⟩⟩
  let ψ : ℂ → opens := fun w ↦ if h : w ∈ opens then ⟨w, h⟩ else x₀
  -- On the pair of pants the retraction is the identity.
  have hψ (w : ThricePuncturedSphere) : e (ψ w) = w := Subtype.ext <| by
    simp only [e, ψ, coe_opensHomeomorph, dite_eq_left (mem_opens.2 w.property)]
  refine ⟨fun t w x ↦ K (t, (ψ w, x)), fun t w x ↦ ?_, ?_, fun t q w x hq ↦ ?_⟩
  · exact hK.contMDiffAt.comp (t, ((w : ℂ), x)) (contMDiffAt_fst.prodMk
      (((opens.contMDiffAt_retraction x₀ (mem_opens.2 w.property)).comp
        (t, ((w : ℂ), x)) contMDiffAt_snd.fst).prodMk contMDiffAt_snd.snd))
  · simpa only [hψ] using hKa.comp_snd fun p : ThricePuncturedSphere × M ↦ (ψ p.1, p.2)
  · have h := hKG t (ψ w, x) (mem_iUnion.2 ⟨q, by simpa only [mem_ofPred, hψ] using hq⟩)
    simp only [G, hψ] at h
    exact h.trans (pairOfPantsPerturbation_eq_smul_endAngularForm (by linarith) x)

end TauCeti.Floer
