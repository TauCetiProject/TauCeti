/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Coisotropic.Neighborhood
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Graph
public import TauCeti.Geometry.Symplectic.Manifold.NeighborhoodGerm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-!
# Weinstein's Lagrangian neighbourhood theorem

Let `σ` be a symplectic form on a Hausdorff, second-countable manifold `M` and let `i : Q → M` be
an embedding of a compact boundaryless manifold `Q` with Lagrangian tangent images. **Weinstein's
Lagrangian neighbourhood theorem**
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`)
says that a neighbourhood of `i(Q)` in `(M, σ)` is symplectomorphic to a neighbourhood of the zero
section in the cotangent bundle `T*Q` with its canonical form `ω = -dλ`, by a map sending each
point `i q` to the zero covector at `q`. So the germ of a symplectic manifold along a compact
Lagrangian submanifold `Q` depends only on `Q`, and every such germ is the cotangent germ: near
`i(Q)`, the pair `(M, i(Q))` looks like `(T*Q, 0_Q)`.

Both `i` and the zero section `0_Q : Q → T*Q` are Lagrangian, so coisotropic, embeddings of `Q`,
and both pull their ambient forms back to zero on `Q`
(`TauCeti.SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero`). The coisotropic
embedding theorem
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap`) therefore compares the
germs of `σ` along `i(Q)` and of `ω` along the zero section. The zero section is a smooth embedding
(`Bundle.isSmoothEmbedding_zeroSection`), and it is Lagrangian
(`TauCeti.CotangentBundle.isLagrangianMap_zeroSection`); the total space `T*Q` is Hausdorff and
second countable because `Q` is, being embedded in `M`.

The linear content of the theorem, the identification of the normal space
`T_(i q) M ⧸ di_q(T_q Q)` with `T*_q Q` by `[v] ↦ σ(di_q ·, v)`, is
`TauCeti.SmoothEmbedding.normalSpaceEquivOfIsLagrangianMap`. Every such chart realizes exactly
this identification: if a map `Ψ` into `T*Q`, symplectic at `i q`, carries `i` to the zero section
near `q`, then the vertical part of `dΨ(v)`, its fibre component in the canonical splitting
`T_(0_q)(T*Q) ≅ T_q Q × T*_q Q` of `TauCeti.Bundle.zeroSectionTangentEquiv`, is `σ(di_q ·, v)`
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.snd_zeroSectionTangentEquiv_mfderiv_apply`, and
`Diffeomorph.snd_zeroSectionTangentEquiv_mfderiv_apply` for the charts of Weinstein's theorem).
Indeed `ω` pairs `d0_q(w) = dΨ(di_q w)` with `dΨ(v)` to the vertical part of `dΨ(v)` at `w`
(`TauCeti.CotangentBundle.eval₂_symplecticForm_mfderiv_zeroSection`), and to `σ(di_q w, v)`
because `Ψ` is symplectic. No choice made in the construction of the chart affects it.

The diagonal of `M × M` is a Lagrangian embedding for `pr₂^* σ - pr₁^* σ`, the negative of the
twisted product. On a compact symplectic manifold, Weinstein's theorem therefore gives a
neighbourhood of the diagonal symplectomorphic to a neighbourhood of the zero section of `T*M`,
by a map sending `(x, x)` to the zero covector at `x`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`). Its normal
identification at `(x, x)` sends the tangent vector `(u, v)` to `σ(·, v - u)`, and its linear model
at a point is `TauCeti.SymplecticForm.diagonalChart`. This is the chart in which the graphs of
symplectomorphisms close to the identity are read as graphs of closed one-forms on `M`, and the
order `v - u` is the sign convention of that reading.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`:
  a compact Lagrangian embedding has a neighbourhood symplectomorphic to a neighbourhood of the
  zero section of its cotangent bundle, each point of the submanifold going to its zero covector.
* `TauCeti.SmoothTwoForm.IsSymplecticMapOn.snd_zeroSectionTangentEquiv_mfderiv_apply`,
  `Diffeomorph.snd_zeroSectionTangentEquiv_mfderiv_apply`: the normal identification of such a
  chart is `[v] ↦ σ(di ·, v)`.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`: the Weinstein
  chart of the diagonal of a compact symplectic manifold, with normal identification
  `(u, v) ↦ σ(·, v - u)`.

## References

* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in
  Mathematics 6 (1971), 329–346.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorems 8.4 and 9.3.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Chapter 10 (the Weinstein chart of the diagonal and the flux homomorphism).
* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II.
-/

public section

noncomputable section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E F H G Q M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]

/-- **Weinstein's Lagrangian neighbourhood theorem.** Let `σ` be a symplectic form on a Hausdorff,
second-countable boundaryless manifold `M`, and let `i : Q → M` be a Lagrangian embedding of a
compact boundaryless manifold `Q`. Then there are open neighbourhoods `U` of `i(Q)` in `M` and `V`
of the zero section in the cotangent bundle `T*Q`, and a diffeomorphism `φ : U → V` pulling the
canonical symplectic form `ω = -dλ` of `T*Q` back to `σ`, with `φ (i q)` the zero covector at `q`
for every `q`. -/
theorem exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding [I.Boundaryless]
    [J.Boundaryless] [CompactSpace Q] [T2Space M] [SecondCountableTopology M]
    {σ : SmoothTwoForm J M} (hσ : σ.IsSymplectic) {i : Q → M}
    (hi : hσ.isNondegenerate.IsLagrangianEmbedding I i) :
    ∃ (U : Opens M) (V : Opens (CotangentBundle I Q))
      (φ : U ≃ₘ⟮J, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V),
      (∀ q, ∃ h : i q ∈ U,
        (φ ⟨i q, h⟩ : CotangentBundle I Q) =
          zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I Q) contMDiff_subtypeVal
            (CotangentBundle.symplecticForm I Q)) =
        SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ := by
  -- `Q` is Hausdorff and second countable as a subspace of `M`, hence so is `T*Q`.
  have : T2Space Q := hi.isEmbedding.t2Space
  have : SecondCountableTopology Q := hi.isEmbedding.secondCountableTopology
  -- The Lagrangian embedding `i` and the zero section `j`, as bundled smooth embeddings.
  let i' : SmoothEmbedding I J ∞ Q M := ⟨⟨i, hi.isImmersion.contMDiff⟩, hi.isSmoothEmbedding⟩
  let ζ := zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ)
  have hζ : IsSmoothEmbedding I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ ζ :=
    isSmoothEmbedding_zeroSection _ (by simp)
  let j : SmoothEmbedding I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ Q (CotangentBundle I Q) :=
    ⟨⟨ζ, hζ.contMDiff⟩, hζ⟩
  have hω := CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)
  have hj : hω.isNondegenerate.IsLagrangianMap I j := CotangentBundle.isLagrangianMap_zeroSection
  -- Both embeddings pull their ambient forms back to zero, since they are isotropic.
  have h : SmoothForm.mpullback j j.contMDiff (CotangentBundle.symplecticForm I Q) =
      SmoothForm.mpullback i' i'.contMDiff σ := by
    rw [(hω.isNondegenerate.isIsotropicMap_iff_mpullback_eq_zero j.contMDiff).1 hj.isIsotropicMap,
      (hσ.isNondegenerate.isIsotropicMap_iff_mpullback_eq_zero i'.contMDiff).1
        hi.isLagrangianMap.isIsotropicMap]
  exact SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap hσ.isClosed hω.isClosed i'
    hi.isLagrangianMap.isCoisotropicMap j hj.isCoisotropicMap h

end TauCeti.SmoothTwoForm.IsSymplectic

/-! ### The normal identification of a Weinstein chart -/

namespace TauCeti.SmoothTwoForm.IsSymplecticMapOn

variable {E F H G Q N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- **The normal identification of a symplectic chart onto the zero section.** Let `Ψ` be a map
from `(N, σ)` to the cotangent bundle `T*Q` with its canonical form, symplectic at `i q`, which
near `q` carries `i : Q → N` to the zero section. Then the vertical part of `dΨ(n)`, for a tangent
vector `n` of `N` at `i q`, is the covector `σ(di_q ·, n)`. So the normal identification of any
such chart along `i` is `[n] ↦ σ(di ·, n)`, whatever chart is chosen. -/
theorem snd_zeroSectionTangentEquiv_mfderiv_apply {σ : SmoothTwoForm J N}
    {Ψ : N → CotangentBundle I Q} {s : Set N}
    (hΨ : σ.IsSymplecticMapOn (CotangentBundle.symplecticForm I Q) Ψ s) {i : Q → N} {q : Q}
    (hΨi : Ψ ∘ i =ᶠ[𝓝 q] zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ))
    (hq : i q ∈ s) (hi : MDifferentiableAt I J i q)
    (hΨd : MDifferentiableAt J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Ψ (i q))
    (n : TangentSpace J (i q)) (w : TangentSpace I q) :
    (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q
        (mfderiv J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Ψ (i q) n)).2 w =
      SmoothBundleForm.eval₂ σ (i q) (mfderiv I J i q w) n := by
  set z₀ := zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q
  set ξ := mfderiv J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Ψ (i q) n
  -- All tangent spaces of `T*Q` are the model space, so the form at `Ψ (i q) = z₀` can be read at
  -- `z₀` on the same vectors.
  have key : ∀ (y : CotangentBundle I Q) (_ : y = z₀) (a b : E × (E →L[ℝ] ℝ)),
      SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) y a b =
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) z₀ a b := by
    rintro _ rfl a b
    rfl
  -- Near `q`, `Ψ ∘ i` is the zero section, so `dΨ ∘ di` is the differential of the zero section.
  have hd : (mfderiv J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Ψ (i q) (mfderiv I J i q w) :
      E × (E →L[ℝ] ℝ)) = mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ)) q w :=
    (mfderiv_comp_apply q hΨd hi w).symm.trans (DFunLike.congr_fun hΨi.mfderiv_eq w)
  calc _ = SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) z₀
        (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ)) q w) ξ :=
        (CotangentBundle.eval₂_symplecticForm_mfderiv_zeroSection q w ξ).symm
    _ = SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) z₀
        (mfderiv J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Ψ (i q) (mfderiv I J i q w)) ξ :=
        congrArg (fun a : E × (E →L[ℝ] ℝ) ↦
          SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) z₀ a ξ) hd.symm
    _ = SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) (Ψ (i q))
        (mfderiv J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Ψ (i q) (mfderiv I J i q w)) ξ :=
        (key _ hΨi.eq_of_nhds _ _).symm
    _ = _ := hΨ.apply hq _ _

end TauCeti.SmoothTwoForm.IsSymplecticMapOn

namespace Diffeomorph

open TauCeti

variable {E F H G Q N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- **The normal identification of a Weinstein chart.** Let `φ : U → V` be a diffeomorphism from an
open subset of `(N, σ)` onto an open subset of `T*Q` pulling the canonical form back to `σ`, which
sends each point `i q` of `U` to the zero covector at `q`, as the charts of Weinstein's theorem
`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`
do. Then the vertical part of `dφ(n)`, for a tangent vector `n` at `i q`, is the covector
`σ(di_q ·, n)`. -/
theorem snd_zeroSectionTangentEquiv_mfderiv_apply {σ : SmoothTwoForm J N} {U : Opens N}
    {V : Opens (CotangentBundle I Q)} (φ : U ≃ₘ⟮J, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)
    (hφ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I Q) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I Q)) =
      SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal σ)
    {i : Q → N} (hU : ∀ q, i q ∈ U)
    (hφi : ∀ q, (φ ⟨i q, hU q⟩ : CotangentBundle I Q) =
      zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q)
    {q : Q} (hi : MDifferentiableAt I J i q) (n : TangentSpace J (i q)) (w : TangentSpace I q) :
    (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q
        (mfderiv J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ ⟨i q, hU q⟩ n)).2 w =
      SmoothBundleForm.eval₂ σ (i q) (mfderiv I J i q w) n := by
  -- Extend `φ` to a partial diffeomorphism `Ψ` from `N` to `T*Q`, symplectic on its source.
  have hU' : Nonempty U := ⟨⟨i q, hU q⟩⟩
  have hV' : Nonempty V := ⟨φ ⟨i q, hU q⟩⟩
  set Ψ := φ.toPartialDiffeomorph.liftOpens hU' hV'
  have hsrc (x : Q) : i x ∈ Ψ.source := by
    rw [PartialDiffeomorph.liftOpens_source]
    exact ⟨⟨i x, hU x⟩, by simp, rfl⟩
  have hΨi : Ψ ∘ i = zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) :=
    funext fun x ↦ by
      rw [Function.comp_apply, ← hφi x]
      simpa only [coe_toPartialDiffeomorph] using
        φ.toPartialDiffeomorph.liftOpens_apply_coe hU' hV' ⟨i x, hU x⟩
  have hd : (mfderiv J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Ψ (i q) n : E × (E →L[ℝ] ℝ)) =
      mfderiv J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ ⟨i q, hU q⟩ n := by
    have hv := φ.toPartialDiffeomorph.mfderiv_liftOpens_apply_coe hU' hV' ⟨i q, hU q⟩ n
    rwa [coe_toPartialDiffeomorph] at hv
  refine (congrArg (fun a : E × (E →L[ℝ] ℝ) ↦ (TauCeti.Bundle.zeroSectionTangentEquiv (I := I)
    (F := E →L[ℝ] ℝ) (V := fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q a).2 w) hd.symm).trans ?_
  exact (φ.isSymplecticMapOn_toPartialDiffeomorph_liftOpens hU' hV'
    hφ).snd_zeroSectionTangentEquiv_mfderiv_apply (Filter.EventuallyEq.of_eq hΨi) (hsrc q) hi
    (Ψ.mdifferentiableAt (by simp) (hsrc q)) n w

end Diffeomorph

/-! ### The Weinstein chart of the diagonal -/

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The Weinstein chart of the diagonal.** Let `σ` be a symplectic form on a compact Hausdorff
second-countable boundaryless manifold `M`, and give `M × M` the form `pr₂^* σ - pr₁^* σ`, the
negative of the twisted product. Then a neighbourhood of the diagonal is symplectomorphic to a
neighbourhood of the zero section of `T*M` with its canonical form `ω = -dλ`, by a map `φ` sending
each diagonal point `(x, x)` to the zero covector at `x`. The normal identification of `φ` at
`(x, x)` sends the tangent vector `(u, v)` to the covector `σ(·, v - u)`: this is the vertical part
of `dφ(u, v)`. -/
theorem exists_diffeomorph_opens_cotangent_diagonal [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    ∃ (U : Opens (M × M)) (V : Opens (CotangentBundle I M))
      (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V),
      (∀ x, ∃ h : (x, x) ∈ U,
        (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
          zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x ∧
        ∀ u v w : TangentSpace I x,
          (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
            (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
            (mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ ⟨(x, x), h⟩
              ((Manifold.tangentSpaceProdEquiv (x, x)).symm (u, v)))).2 w =
            SmoothBundleForm.eval₂ σ x w (v - u)) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
            (CotangentBundle.symplecticForm I M)) =
        SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal
          (-σ.twistedProd σ) := by
  -- The diagonal is Lagrangian for `-(pr₁^* σ - pr₂^* σ)`, so Weinstein's theorem applies.
  have hτ := (hσ.twistedProd hσ).smul (-1) (by norm_num)
  have hdiag : hτ.isNondegenerate.IsLagrangianEmbedding I (fun x : M ↦ (x, x)) :=
    (IsNondegenerate.isLagrangianEmbedding_smul_iff (-1) (by norm_num)).2
      (IsNondegenerate.isLagrangianEmbedding_diagonal hσ.isNondegenerate)
  obtain ⟨U, V, φ, hφ, hpull⟩ :=
    hτ.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding hdiag
  replace hpull := hpull.trans (congrArg _ (neg_one_smul ℝ (σ.twistedProd σ)))
  refine ⟨U, V, φ, fun x ↦ ⟨(hφ x).1, (hφ x).2, fun u v w ↦ ?_⟩, hpull⟩
  -- The normal identification of the chart, evaluated on the tangent vector `(w, w)` of the
  -- diagonal: `-(σ(w, u) - σ(w, v)) = σ(w, v - u)`.
  refine (φ.snd_zeroSectionTangentEquiv_mfderiv_apply hpull (fun y ↦ (hφ y).1)
    (fun y ↦ (hφ y).2) (mdifferentiableAt_id.prodMk mdifferentiableAt_id) _ w).trans ?_
  -- The diagonal has differential `w ↦ (w, w)`.
  have hw := DFunLike.congr_fun (mfderiv_prodMk (I := I) (I' := I) (I'' := I) (x := x)
    (f := id) (g := id) mdifferentiableAt_id mdifferentiableAt_id) w
  rw [mfderiv_id] at hw
  have hw₁ : ((Manifold.tangentSpaceProdEquiv (x, x))
      (mfderiv I (I.prod I) (fun y : M ↦ (y, y)) x w)).1 = w := by
    rw [Manifold.tangentSpaceProdEquiv_apply]
    exact congrArg Prod.fst hw
  have hw₂ : ((Manifold.tangentSpaceProdEquiv (x, x))
      (mfderiv I (I.prod I) (fun y : M ↦ (y, y)) x w)).2 = w := by
    rw [Manifold.tangentSpaceProdEquiv_apply]
    exact congrArg Prod.snd hw
  rw [SmoothBundleForm.eval₂_neg, eval₂_twistedProd, hw₁, hw₂,
    ContinuousLinearEquiv.apply_symm_apply, SmoothBundleForm.eval₂_sub_right]
  exact neg_sub _ _

end TauCeti.SmoothTwoForm.IsSymplectic
