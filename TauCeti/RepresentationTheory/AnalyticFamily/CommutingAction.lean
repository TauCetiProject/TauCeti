/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.WeakJet.Section
public import TauCeti.RepresentationTheory.GKModule.CommutingAction
import TauCeti.Algebra.FreeAlgebra
import TauCeti.RepresentationTheory.AnalyticFamily.Basic

/-!
# Constituents of the fibres of an analytic family of adelic modules

Let `V` carry a family of joint actions of `𝔤`, `K` and `G`, depending analytically on a parameter
`x`, and let `W` carry a fixed joint action. Here `𝔤` and `K` belong to the real points of a
reductive group and `G` is its group of finite adelic points, `V` is a space of induced
representations restricted to a maximal compact subgroup, and `W` is the space of automorphic forms.

The Eisenstein series are intertwining maps from `V` to `W` that are meromorphic in `x`. The orders
of their poles at a parameter `a` need not be bounded on `V`, so in general no scalar function
clears all poles. For an admissible induced representation, the vectors fixed by a compact open
subgroup of `G` and lying in finitely many `K`-types form a finite-dimensional subspace `F`, and on
`F` a scalar function clears the poles. So the data are finite-dimensional subspaces `F i` with
union `V`, and for each `i` an analytic family of maps `E i x : F i → W`, the Eisenstein series
multiplied by a function depending on `i`. These maps intertwine the action of every element of the
free algebra on `𝔤 ⊕ K ⊕ G`, on the vectors that it does not move out of `F i`. In addition the
joint action has to project any finite set of vectors to `F i`, uniformly near `a`.

If each family `E i x` is injective for one parameter `x`, then every irreducible subquotient of the
fibre at a parameter `a` is a subquotient of `W`, even when no `E i a` is injective
(`TauCeti.GKModule.CommutingAction.IsSubquotientOf.of_analyticFamily`). An irreducible admissible
subquotient of the space of automorphic forms is by definition an automorphic representation, so
this is the step that shows that the constituents of a representation induced from a cuspidal
representation are automorphic, once the Eisenstein series are known to be meromorphic with the
expected constant terms.

## Main results

* `TauCeti.GKModule.CommutingAction.IsSubquotientOf.of_analyticFamily`: irreducible subquotients
  of a fibre are subquotients of the target.

## References

* R. P. Langlands, *On the notion of an automorphic representation*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 203–207.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, in the same volume,
  189–202, §4.6.
-/

public section

open Filter Topology Module

namespace TauCeti.GKModule.CommutingAction

variable {𝕜 P 𝔤 K G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤] [Monoid K]
  {Ad : Representation 𝕜 K 𝔤} [Representation.IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module 𝕜 V] [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module 𝕜 W] [LieRingModule 𝔤 W] [LieModule 𝕜 𝔤 W]
  {D : Type*} [AddCommGroup D] [Module 𝕜 D] [LieRingModule 𝔤 D] [LieModule 𝕜 𝔤 D]
  {M₀ : GKModule Ad V} {M : GKModule Ad W} {N : GKModule Ad D}

/-- **Irreducible subquotients of a fibre of an analytic family occur in the target.** Let `T x` be
operators on `V` indexed by `𝔤 ⊕ K ⊕ G` that are analytic at `a` and are those of the joint action
`A₀` for `x = a`, and let `L` be a separating space of functionals on `W` that is stable under the
joint action `A`. Let `V` be the union of finite-dimensional subspaces `F i`, such that for every
finite set of vectors some element of the free algebra on `𝔤 ⊕ K ⊕ G` maps them into `F i` for all
parameters near `a` and acts as the identity on `F i` at `a`. For each `i` let `E i x : F i → W` be
linear maps that, tested on `L`, are analytic on a preconnected set `S i` containing `a`, with jets
at `a` in `W`, that are injective for one parameter in `S i`, and that intertwine the actions near
`a` of every element of the free algebra on the vectors that it keeps in `F i` near `a`. Then every
irreducible subquotient of `A₀` is a subquotient of `A`. -/
theorem IsSubquotientOf.of_analyticFamily [Monoid G] {A₀ : CommutingAction M₀ G}
    {A : CommutingAction M G} {B : CommutingAction N G} (hB : B.IsSubquotientOf A₀)
    (hirr : B.IsIrreducible) {L : Submodule 𝕜 (Dual 𝕜 W)} (hL : L.dualCoannihilator = ⊥)
    (hLA : ∀ j, ∀ ℓ ∈ L, ℓ ∘ₗ A.operator j ∈ L) {T : P → 𝔤 ⊕ K ⊕ G → Module.End 𝕜 V} {a : P}
    (hTa : T a = A₀.operator) (hT : ∀ j v, (fun x ↦ T x j v) ∈ analyticSections 𝕜 V a)
    {ι : Type*} {F : ι → Submodule 𝕜 V} [∀ i, FiniteDimensional 𝕜 (F i)] (hF : ∀ v, ∃ i, v ∈ F i)
    (hFr : ∀ i, ∀ t : Finset V, ∃ r : FreeAlgebra 𝕜 (𝔤 ⊕ K ⊕ G),
      (∀ v ∈ t, ∀ᶠ x in 𝓝 a, FreeAlgebra.lift 𝕜 (T x) r v ∈ F i) ∧
        ∀ v ∈ F i, FreeAlgebra.lift 𝕜 (T a) r v = v)
    {E : ∀ i, P → F i →ₗ[𝕜] W} {S : ι → Set P} (hS : ∀ i, IsPreconnected (S i))
    (ha : ∀ i, a ∈ S i) (hE : ∀ i v, ∀ ℓ ∈ L, AnalyticOnNhd 𝕜 (fun x ↦ ℓ (E i x v)) (S i))
    (hEa : ∀ i v, (fun x ↦ E i x v) ∈ L.weakJetFamilies a)
    (hEb : ∀ i, ∃ b ∈ S i, Function.Injective (E i b))
    (hET : ∀ i (r : FreeAlgebra 𝕜 (𝔤 ⊕ K ⊕ G)) (v : F i),
      (∀ᶠ x in 𝓝 a, FreeAlgebra.lift 𝕜 (T x) r v ∈ F i) →
        ∀ᶠ x in 𝓝 a, ∀ h : FreeAlgebra.lift 𝕜 (T x) r v ∈ F i,
          E i x ⟨_, h⟩ = FreeAlgebra.lift 𝕜 A.operator r (E i x v)) :
    B.IsSubquotientOf A := by
  obtain ⟨U, hU, q, hq, hqs⟩ := isSubquotientOf_iff_operator.1 hB
  obtain ⟨hD, hDtop⟩ := isIrreducible_iff_operator.1 hirr
  obtain ⟨d, hd⟩ := exists_ne (0 : D)
  obtain ⟨u₀, rfl⟩ := hqs d
  obtain ⟨i, hu₀F⟩ := hF u₀
  obtain ⟨b, hb, hEb⟩ := hEb i
  -- The joint actions on `W` and `D` are modules over the free algebra `R` on `𝔤 ⊕ K ⊕ G`.
  let R := FreeAlgebra 𝕜 (𝔤 ⊕ K ⊕ G)
  let : Module R W := Module.compHom W (FreeAlgebra.lift 𝕜 A.operator).toRingHom
  let : Module R D := Module.compHom D (FreeAlgebra.lift 𝕜 B.operator).toRingHom
  have hW (r : R) (w : W) : r • w = FreeAlgebra.lift 𝕜 A.operator r w := rfl
  have hD' (r : R) (d : D) : r • d = FreeAlgebra.lift 𝕜 B.operator r d := rfl
  have : IsScalarTower 𝕜 R W := ⟨fun c r w ↦ by simp [hW]⟩
  have : IsScalarTower 𝕜 R D := ⟨fun c r w ↦ by simp [hD']⟩
  have hWι (i) (w : W) : FreeAlgebra.ι 𝕜 i • w = A.operator i w := by simp [hW]
  have hDι (i) (d : D) : FreeAlgebra.ι 𝕜 i • d = B.operator i d := by simp [hD']
  have : IsSimpleModule R D := by
    refine (isSimpleModule_iff ..).2 ⟨fun Z ↦ or_iff_not_imp_left.2 fun hZ ↦ ?_⟩
    have := hDtop (Z.restrictScalars 𝕜) (fun i v hv ↦ hDι i v ▸ Z.smul_mem _ hv) (by simpa using hZ)
    simpa using this
  have hfam : IsAnalyticIntertwiningFamily L (fun x ↦ FreeAlgebra.lift 𝕜 (T x)) (E i) a := by
    refine .of_adjoin_eq_top (FreeAlgebra.adjoin_range_ι 𝕜 _) ?_ ?_ (hEa i) (hET i)
    · rintro _ ⟨j, rfl⟩ ℓ hℓ
      convert hLA j ℓ hℓ using 2
      ext w
      exact hWι j w
    · rintro _ ⟨j, rfl⟩ v
      simpa using hT j v
  -- `R` acts on `U` through the restricted operators, compatibly with the inclusion and with `q`.
  let ρ (i : 𝔤 ⊕ K ⊕ G) : Module.End 𝕜 U := (A₀.operator i).restrict (hU i)
  have hUR (r : R) (u : U) : (FreeAlgebra.lift 𝕜 ρ r u : V) = FreeAlgebra.lift 𝕜 (T a) r u := by
    rw [hTa]
    exact FreeAlgebra.map_lift_apply (T := U.subtype)
      (fun i u ↦ by rw [LinearMap.restrict_apply, Submodule.subtype_apply, Submodule.subtype_apply])
      r u
  have hqρ (i) (u : U) : q (ρ i u) = B.operator i (q u) := by
    rw [LinearMap.restrict_apply]
    exact hq i u
  obtain ⟨Z, f, hf⟩ := hfam.exists_surjective hL (hS i) (ha i) hb (hE i) hEb (hFr i)
    (fun r u hu ↦ hUR r ⟨u, hu⟩ ▸ Subtype.property _)
    (fun r u ↦ (congrArg q (Subtype.ext (hUR r u).symm)).trans (FreeAlgebra.map_lift_apply hqρ r u))
    hu₀F hd
  refine isSubquotientOf_iff_operator.2 ⟨Z.restrictScalars 𝕜,
    fun i w hw ↦ hWι i w ▸ Z.smul_mem _ hw, f.restrictScalars 𝕜, fun i z ↦ ?_, hf⟩
  rw [← hDι]
  exact (congrArg f (Subtype.ext (hWι i z).symm)).trans (f.map_smul (FreeAlgebra.ι 𝕜 i) z)

end TauCeti.GKModule.CommutingAction
