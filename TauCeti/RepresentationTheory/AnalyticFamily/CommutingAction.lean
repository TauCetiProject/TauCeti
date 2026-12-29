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
`x`, and let `E x : V → W` be analytic maps intertwining them with a fixed joint action on `W`.
Here `𝔤` and `K` belong to the real points of a reductive group and `G` is its group of finite
adelic points, `V` is a space of induced representations restricted to a maximal compact subgroup,
`W` is the space of automorphic forms, and `E` is an Eisenstein series multiplied by a function
that clears its poles.

If the maps `E x` are generically injective, then every irreducible subquotient of the fibre at a
parameter `a` is a subquotient of `W`, even when `E a` is not injective
(`TauCeti.GKModule.CommutingAction.IsSubquotientOf.of_analyticFamily`). An irreducible admissible
subquotient of the space of automorphic forms is by definition an automorphic representation, so
this is the step that shows that the constituents of a representation induced from a cuspidal
representation are automorphic, once the Eisenstein series are known to be meromorphic with the
expected constant terms.

Generic injectivity is only required on finite-dimensional subspaces. Each vector must lie in a
finite-dimensional subspace `F` on which some `E b` is injective, and onto which the joint action
projects any finite set of vectors, uniformly near `a`. For an admissible induced representation
one takes for `F` the vectors fixed by a compact open subgroup of `G` and lying in finitely many
`K`-types.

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
`A₀` for `x = a`. Let `E x : V → W` be linear maps that intertwine them with the joint action `A`
near `a` and that are analytic on a preconnected set `S` containing `a`, when tested on a separating
`A`-stable space `L` of functionals on `W`, with jets at `a` in `W`. Suppose that each vector of `V`
lies in a finite-dimensional subspace `F` such that `E b` is injective on `F` for some `b ∈ S`, and
such that for every finite set of vectors some element of the free algebra on `𝔤 ⊕ K ⊕ G` maps them
into `F` for all parameters near `a` and acts as the identity on `F` at `a`. Then every irreducible
subquotient of `A₀` is a subquotient of `A`. -/
theorem IsSubquotientOf.of_analyticFamily [Monoid G] {A₀ : CommutingAction M₀ G}
    {A : CommutingAction M G} {B : CommutingAction N G} (hB : B.IsSubquotientOf A₀)
    (hirr : B.IsIrreducible) {L : Submodule 𝕜 (Dual 𝕜 W)} (hL : L.dualCoannihilator = ⊥)
    (hLA : ∀ i, ∀ ℓ ∈ L, ℓ ∘ₗ A.operator i ∈ L) {T : P → 𝔤 ⊕ K ⊕ G → Module.End 𝕜 V}
    {E : P → V →ₗ[𝕜] W} {a : P} {S : Set P} (hS : IsPreconnected S) (ha : a ∈ S)
    (hTa : T a = A₀.operator) (hT : ∀ i v, (fun x ↦ T x i v) ∈ analyticSections 𝕜 V a)
    (hE : ∀ v, ∀ ℓ ∈ L, AnalyticOnNhd 𝕜 (fun x ↦ ℓ (E x v)) S)
    (hEa : ∀ v, (fun x ↦ E x v) ∈ weakJetFamilies L a)
    (hET : ∀ i v, ∀ᶠ x in 𝓝 a, E x (T x i v) = A.operator i (E x v))
    (hF : ∀ v : V, ∃ F : Submodule 𝕜 V, FiniteDimensional 𝕜 F ∧ v ∈ F ∧
      (∃ b ∈ S, Disjoint F (E b).ker) ∧ ∀ t : Finset V, ∃ r : FreeAlgebra 𝕜 (𝔤 ⊕ K ⊕ G),
        (∀ v ∈ t, ∀ᶠ x in 𝓝 a, FreeAlgebra.lift 𝕜 (T x) r v ∈ F) ∧
          ∀ v ∈ F, FreeAlgebra.lift 𝕜 (T a) r v = v) :
    B.IsSubquotientOf A := by
  obtain ⟨U, hU, q, hq, hqs⟩ := isSubquotientOf_iff_operator.1 hB
  obtain ⟨hD, hDtop⟩ := isIrreducible_iff_operator.1 hirr
  obtain ⟨d, hd⟩ := exists_ne (0 : D)
  obtain ⟨u₀, rfl⟩ := hqs d
  obtain ⟨F, hFfin, hu₀F, ⟨b, hb, hFb⟩, hFr⟩ := hF u₀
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
  have hfam : IsAnalyticIntertwiningFamily L (fun x ↦ FreeAlgebra.lift 𝕜 (T x)) E a := by
    refine .of_adjoin_eq_top (FreeAlgebra.adjoin_range_ι 𝕜 _) ?_ ?_ hEa ?_
    · rintro _ ⟨i, rfl⟩ ℓ hℓ
      convert hLA i ℓ hℓ using 2
      ext w
      exact hWι i w
    · rintro _ ⟨i, rfl⟩ v
      simpa using hT i v
    · rintro _ ⟨i, rfl⟩ v
      simpa [hWι] using hET i v
  -- `R` acts on `U` through the restricted operators, compatibly with the inclusion and with `q`.
  let ρ (i : 𝔤 ⊕ K ⊕ G) : Module.End 𝕜 U := (A₀.operator i).restrict (hU i)
  have hUR (r : R) (u : U) : (FreeAlgebra.lift 𝕜 ρ r u : V) = FreeAlgebra.lift 𝕜 (T a) r u :=
    hTa ▸ FreeAlgebra.map_lift_apply (T := U.subtype) (fun _ _ ↦ rfl) r u
  obtain ⟨Z, f, hf⟩ := hfam.exists_surjective hL hS ha hb hE hFb hFr
    (fun r u hu ↦ hUR r ⟨u, hu⟩ ▸ Subtype.property _)
    (fun r u ↦ (congrArg q (Subtype.ext (hUR r u).symm)).trans (FreeAlgebra.map_lift_apply hq r u))
    hu₀F hd
  refine isSubquotientOf_iff_operator.2 ⟨Z.restrictScalars 𝕜,
    fun i w hw ↦ hWι i w ▸ Z.smul_mem _ hw, f.restrictScalars 𝕜, fun i z ↦ ?_, hf⟩
  rw [← hDι]
  exact (congrArg f (Subtype.ext (hWι i z).symm)).trans (f.map_smul (FreeAlgebra.ι 𝕜 i) z)

end TauCeti.GKModule.CommutingAction
