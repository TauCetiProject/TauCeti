/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.PoleBound
public import TauCeti.AlgebraicGeometry.Shtuka.Global.Coarsen
public import TauCeti.AlgebraicGeometry.Shtuka.Global.LineBundleAction.Basic
public import TauCeti.AlgebraicGeometry.Shtuka.Global.NoLeg
public import TauCeti.AlgebraicGeometry.Shtuka.Global.TwoLeg

/-!
# Global shtukas with bounded modifications

Let `X` be a separated smooth curve over a finite field `k`, and let

`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m ≅ (Frob_S × id_X)^* E₀`

be a global shtuka of rank `n` over `S` with legs `(x_i)_{i ∈ I}` and ordered partition
`c : I → Fin m`. Its modifications may have arbitrary poles along the graphs `Γ_{x_i}`. For
multiplicities `b, b' : I → ℕ` this file defines the property that the poles of `E_j ⤳ E_{j + 1}`
are bounded by the divisor `∑ b_i Γ_{x_i}` and those of its inverse by `∑ b'_i Γ_{x_i}`, where the
sums are over the legs `i` in the block `j`. In other words, inside the sheaf of sections of
`E_{j + 1}` with arbitrary poles along the graphs,

`E_{j + 1}(-∑ b'_i Γ_{x_i}) ⊆ E_j ⊆ E_{j + 1}(∑ b_i Γ_{x_i})`.

This is a bound by lattices for `GL_n`; the finer bounds of the modification at `x_i` by a dominant
coweight of `GL_n` are not treated here.

The bounds are stable under base change in `S`, under merging blocks of legs and under tensoring
with line bundles on `X`, and multiplicities add up when legs collide. If `S × X` is quasi-compact,
every shtuka satisfies the bounds `b_i = b'_i = N` for all large `N`. A shtuka satisfies the bounds
`b = b' = 0` if and only if its modifications, which are given outside the graphs of the legs,
extend to isomorphisms of bundles on `S × X`. It then amounts to one bundle `E` with an isomorphism
`(Frob_S × id_X)^* E ≅ E`. If `X` is proper, over a separably closed field these are the constant
shtukas of the vector bundles on `X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.isPoleBounded`: the shtukas with bounded modifications;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isPoleBounded.baseChange`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.isPoleBounded.coarsen`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.isPoleBounded_actionObj_iff`: compatibility with base
  change, merging of blocks and tensoring with line bundles;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isPoleBounded_restrict_comp_iff`:
  multiplicities add up when legs collide;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.eventually_isPoleBounded`: every shtuka is bounded;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isPoleBounded_zero_iff`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.isPoleBounded_zero_eq_essImage_ofBundle`: the shtukas
  without poles;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isTwoLeg_le_isPoleBounded`: the bounds satisfied by the
  shtukas with one pole and one zero of Drinfeld.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Sections 1 and 2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

universe w w' u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {J : Type w'} [Fintype J] {m m' n : ℕ} {ha : Nat.card k = p ^ a}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {d : J → Fin m} {y : J → (S ⟶ Over.mk f)}
  {b b' : I → ℕ} {e e' : J → ℕ}

/-- The property of a global shtuka with legs `x_i` that, for every `j`, the poles of
`E_j ⤳ E_{j + 1}` are bounded by the divisor `∑ b_i Γ_{x_i}`, and those of its inverse by
`∑ b'_i Γ_{x_i}`, the sums being over the legs in the block `j`. -/
def isPoleBounded (b b' : I → ℕ) : ObjectProperty (GlobalShtuka ha c n x) :=
  (ModificationChain.isPoleBounded (legsIdeal c x b) (legsIdeal c x b')).inverseImage
    (forget ha c n x)

/-- A global shtuka has poles bounded by `b` and `b'` if and only if its chain of modifications has
poles bounded by the corresponding ideals of the legs. -/
theorem isPoleBounded_iff {E : GlobalShtuka ha c n x} : isPoleBounded b b' E ↔
    ModificationChain.isPoleBounded (legsIdeal c x b) (legsIdeal c x b') E.chain := Iff.rfl

/-- Bounds on the poles of a global shtuka only depend on its isomorphism class. -/
instance : (isPoleBounded (ha := ha) (c := c) (n := n) (x := x) b b').IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.inverseImage _ _).IsClosedUnderIsomorphisms

/-- Bounds on the poles are weaker for larger multiplicities. -/
@[gcongr]
theorem isPoleBounded_mono {b₁ b₁' : I → ℕ} (hb : b ≤ b₁) (hb' : b' ≤ b₁') :
    isPoleBounded (ha := ha) (c := c) (n := n) (x := x) b b' ≤ isPoleBounded b₁ b₁' :=
  fun _ hE ↦ isPoleBounded_iff.mpr <| ModificationChain.isPoleBounded_anti
    (legsIdeal_antitone c x hb) (legsIdeal_antitone c x hb') _ (isPoleBounded_iff.mp hE)

/-- The constant shtukas satisfy all bounds on the poles. -/
@[simp]
theorem isPoleBounded_ofBundle_obj (b b' : I → ℕ) (V : FiniteLocallyFreeSheaf.FixedRank X n) :
    isPoleBounded b b' ((ofBundle ha c n x).obj V) := by
  rw [isPoleBounded_iff, ofBundle_obj_chain]
  exact ModificationChain.isPoleBounded_const _ _ _

/-- The trivial shtuka satisfies all bounds on the poles. -/
@[simp]
theorem isPoleBounded_trivial (b b' : I → ℕ) : isPoleBounded b b' (trivial ha c n x) := by
  rw [isPoleBounded_iff, trivial_chain]
  exact ModificationChain.isPoleBounded_trivial _ _

/-- Change of legs keeps the bounds on the poles if the divisors of the new legs are larger. This
covers adding legs, with any multiplicities. -/
theorem isPoleBounded.restrict {E : GlobalShtuka ha c n x} (hE : isPoleBounded b b' E)
    (h : ∀ j, legsCompl d y j ≤ legsCompl c x j) (hb : legsIdeal d y e ≤ legsIdeal c x b)
    (hb' : legsIdeal d y e' ≤ legsIdeal c x b') :
    isPoleBounded e e' ((GlobalShtuka.restrict h).obj E) := by
  rw [isPoleBounded_iff, restrict_obj_chain]
  exact ModificationChain.isPoleBounded_anti hb hb' _ ((isPoleBounded_iff.mp hE).restrict h)

/-- **Multiplicities add up when legs collide.** If the legs `y` are repeated along a surjection
`ζ : I → J`, a shtuka has poles bounded by multiplicities `b` and `b'` at the repeated legs if and
only if its poles at the legs `y` are bounded by the sums of `b` and `b'` over the fibres of `ζ`.
The functor `restrict` is here that of the equivalence `reindexEquivalence hζ d y`. -/
theorem isPoleBounded_restrict_comp_iff [DecidableEq J] {ζ : I → J} (hζ : ζ.Surjective)
    {E : GlobalShtuka ha d n y} :
    isPoleBounded b b'
        ((GlobalShtuka.restrict fun j ↦ (legsCompl_comp_of_surjective hζ d y j).le).obj E) ↔
      isPoleBounded (fun l ↦ ∑ i with ζ i = l, b i) (fun l ↦ ∑ i with ζ i = l, b' i) E := by
  rw [isPoleBounded_iff, isPoleBounded_iff, restrict_obj_chain,
    funext (legsIdeal_comp_index ζ d y b), funext (legsIdeal_comp_index ζ d y b')]
  exact ModificationChain.isPoleBounded_restrict_iff_of_eq (legsCompl_comp_of_surjective hζ d y)

/-- **Merging blocks of bounded shtukas.** If the blocks `l` of `c` with `s j ≤ l < s (j + 1)` are
merged into the block `j` of `d`, the merged shtuka satisfies the bounds on the poles with the same
multiplicities at the legs. -/
theorem isPoleBounded.coarsen {E : GlobalShtuka ha c n x} (hE : isPoleBounded b b' E)
    {d : I → Fin m'} (s : Fin (m' + 1) →o Fin (m + 1)) (hs₀ : s 0 = 0)
    (hsₗ : s (Fin.last m') = Fin.last m)
    (hcd : ∀ i, s (d i).castSucc ≤ (c i).castSucc ∧ (c i).castSucc < s (d i).succ) :
    isPoleBounded b b' ((GlobalShtuka.coarsen s hs₀ hsₗ
      (legsCompl_le_legsCompl_of_mem_block x s hcd)).obj E) := by
  rw [isPoleBounded_iff, coarsen_obj_chain, funext (legsIdeal_eq_prod_of_mem_block x b s hcd),
    funext (legsIdeal_eq_prod_of_mem_block x b' s hcd)]
  exact (isPoleBounded_iff.mp hE).coarsen s _

/-- Tensoring a global shtuka with a line bundle on `X` does not change the bounds on its poles. -/
@[simp]
theorem isPoleBounded_actionObj_iff (L : InvertibleSheaf X) {E : GlobalShtuka ha c n x} :
    isPoleBounded b b' (L ⊙ₗ E) ↔ isPoleBounded b b' E := by
  rw [isPoleBounded_iff, isPoleBounded_iff, actionObj_chain,
    ModificationChain.isPoleBounded_actionObj_iff]

/-- **Drinfeld's shtukas are bounded.** For a global shtuka with two legs and the two minuscule
bounds, `E₀ ⤳ E₁` has no poles and its inverse has at most simple poles along the graph of the pole,
while `E₁ ⤳ E₂` has at most simple poles along the graph of the zero and its inverse has none. -/
theorem isTwoLeg_le_isPoleBounded (ha : Nat.card k = p ^ a) (pole zero : S ⟶ Over.mk f) (r : ℕ) :
    isTwoLeg ha pole zero r ≤ isPoleBounded ![0, 1] ![1, 0] := fun E hE ↦ by
  obtain ⟨h₀, h₁⟩ := isTwoLeg_iff.mp hE
  refine isPoleBounded_iff.mpr (ModificationChain.isPoleBounded_iff.mpr
    (Fin.forall_fin_two.mpr ⟨⟨h₀.hasPolesBoundedBy _, ?_⟩, ?_, h₁.hasPolesBoundedBy _⟩))
  · rw [legsIdeal_eq_pow (p := id) _ _ (i := 0) fun _ ↦ Iff.rfl]
    simpa using h₀.hasPolesBoundedBy_inv
  · rw [legsIdeal_eq_pow (p := id) _ _ (i := 1) fun _ ↦ Iff.rfl]
    simpa using h₁.hasPolesBoundedBy_inv

section Curve

variable [IsSeparated f] [SmoothOfRelativeDimension 1 f]

/-- **Base change of bounded shtukas.** Base change along `φ : S' ⟶ S` keeps the bounds on the
poles, with the same multiplicities at the legs `φ ≫ x_i`. -/
theorem isPoleBounded.baseChange {E : GlobalShtuka ha c n x} (hE : isPoleBounded b b' E)
    (φ : S' ⟶ S) : isPoleBounded b b'
      ((GlobalShtuka.baseChange φ fun j ↦ (legsCompl_comp c φ x j).le).obj E) := by
  rw [isPoleBounded_iff, baseChange_obj_chain]
  exact (isPoleBounded_iff.mp hE).baseChange_legsIdeal φ _

/-- **Every global shtuka is bounded** if `S × X` is quasi-compact, for instance if `S` and `X` are:
the poles of the modifications and of their inverses are bounded by `N ∑ Γ_{x_i}` for all
sufficiently large `N`. -/
theorem eventually_isPoleBounded [CompactSpace ↥(Limits.pullback S.hom f)]
    (E : GlobalShtuka ha c n x) :
    ∀ᶠ N : ℕ in Filter.atTop, isPoleBounded (fun _ ↦ N) (fun _ ↦ N) E :=
  E.chain.eventually_isPoleBounded_legsIdeal.mono fun _ ↦ isPoleBounded_iff.mpr

/-- **Shtukas without poles.** All multiplicities of the bounds may be taken to be zero if and only
if the chain of the shtuka is isomorphic to a constant chain `V ⤳ ⋯ ⤳ V`. The shtuka then amounts to
the bundle `V` with the isomorphism `(Frob_S × id_X)^* V ≅ V`. -/
theorem isPoleBounded_zero_iff {E : GlobalShtuka ha c n x} :
    isPoleBounded 0 0 E ↔ (ModificationChain.const n (legsCompl c x)).essImage E.chain := by
  rw [isPoleBounded_iff, legsIdeal_zero,
    ModificationChain.isPoleBounded_top_eq_essImage_const fun _ ↦ inferInstance]

end Curve

/-- **Shtukas without poles come from the curve.** Let `X` be a smooth proper curve over `k` and let
`Ω` be a separably closed extension of `k`. The global shtukas over `Spec Ω` whose modifications
have no poles in either direction are the constant shtukas of the vector bundles on `X`. -/
theorem isPoleBounded_zero_eq_essImage_ofBundle [IsProper f]
    [SmoothOfRelativeDimension 1 f] {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra k Ω]
    (x : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)) :
    isPoleBounded (ha := ha) (c := c) (n := n) (x := x) 0 0 = (ofBundle ha c n x).essImage := by
  refine le_antisymm (fun E hE ↦ ?_) fun E ⟨V, ⟨e⟩⟩ ↦
    (isPoleBounded 0 0).prop_of_iso e (isPoleBounded_ofBundle_obj 0 0 V)
  rw [isPoleBounded_iff, legsIdeal_zero,
    ModificationChain.isPoleBounded_top_iff fun _ ↦ inferInstance] at hE
  choose φ hφ using hE
  exact mem_essImage_ofBundle_of_modification_eq_map E φ fun j ↦ (congrArg Iso.hom (hφ j)).symm

end TauCeti.AlgebraicGeometry.GlobalShtuka
