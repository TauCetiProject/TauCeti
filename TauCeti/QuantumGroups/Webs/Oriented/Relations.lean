/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.WebExpr.Symmetry
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
public import Mathlib.Data.Finsupp.Basic

/-!
# The defining relations of oriented `gl(N)` webs

The oriented `gl(N)` web category of Cautis–Kamnitzer–Morrison and Tubbenhauer–Vaz–Wedrich is
presented on the raw web syntax `WebExpr ℕ` by local relations with coefficients in
`ℤ[q, q⁻¹]` (here `ℤ[T;T⁻¹]`, with `q = T 1`). This file writes these relations down as formal
`ℤ[T;T⁻¹]`-linear combinations of raw webs with natural labels, `WebExpr ℕ s t →₀ ℤ[T;T⁻¹]`,
which are to be set equal to zero. A relation instance may contain edges labelled `0`; such an
edge is deleted when the relation is imposed, by zero-label erasure. An edge whose label exceeds
`N` makes a diagram zero; this is the relation `OWeb.IsRelation.strand`.

The webs entering the relations are:

* `OWeb.rungE` and `OWeb.rungF`: the divided-power rungs `E^(r) 1_(k,l)` and `F^(r) 1_(k,l)`
  between two adjacent upward strands, which move `r` from the right strand to the left one, and
  from the left strand to the right one;
* `OWeb.sideLoop k l`: a `k↑` strand with an `l`-labelled side loop of opposite orientation;
* `OWeb.mixedSquare`: the square on `1↑ 1↓` whose vertical edges are `2↑` and `2↓`;
* `OWeb.dualExchange` and `OWeb.dualExchangeInv`: the webs `φ_k : k↓ → (N - k)↑ N↓` and
  `ψ_k : (N - k)↑ N↓ → k↓` built from the determinant strand `N↑`.

`OWeb.IsRelation N` collects the relation instances: the vanishing of strands with a label above
`N`; the pivotal rotation of merges and splits; associativity; the digon, oriented digon, rung
squash and square switch relations (CKM (2.4)–(2.10)); the mixed square relation; the
invertibility of the determinant; and the dual exchange relations; together with the mirror image
of every instance. The pivotal rotation, associativity, digon, oriented digon, rung squash and
square switch families are stated for all natural labels: an instance with a boundary label above
`N` holds automatically once strands with a label above `N` vanish, and the instances with labels
`0` are part of the presentation (relation (2.5) with `k = 0` is the value of a circle). The
remaining families keep their own label ranges: the mixed square relation is imposed for `N ≥ 2`
on labels `1` and `2`, the determinant relation on the label `N`, and the dual exchange relations
for `1 ≤ k ≤ N - 1`.

## References

* S. Cautis, J. Kamnitzer and S. Morrison, *Webs and quantum skew Howe duality*, Math. Ann. 360
  (2014), §2, relations (2.3)–(2.13).
* D. Tubbenhauer, P. Vaz and P. Wedrich, *Super q-Howe duality and web categories*, Algebr. Geom.
  Topol. 17 (2017), Definitions 2.1–2.7.
* B. Elias, *Light ladders and clasp conjectures*, arXiv:1510.06840v1, Definition 2.5.
* H. Queffelec and A. Sartori, *Mixed quantum skew Howe duality and link invariants of type A*,
  arXiv:1504.01225v2, Definitions 5.1 and 6.5, (6.4)–(6.5) and (6.15c)–(6.15d).
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace OWeb

open WebExpr

/-! ### The webs entering the relations -/

/-- The divided-power rung `E^(r) 1_(a,b) : a↑ b↑ → c↑ d↑` with `c = a + r` and `b = d + r`: split
the right strand into `r` and `d`, then merge `a` with `r`. It moves `r` from the right strand to
the left one. -/
def rungE {a b c d r : ℕ} (hc : a + r = c) (hb : d + r = b) :
    WebExpr ℕ [(a, true), (b, true)] [(c, true), (d, true)] :=
  comp (tensor (id [(a, true)]) (split (a := r) (b := d) ((Nat.add_comm r d).trans hb)))
    (tensor (merge hc) (id [(d, true)]))

theorem rungE_def {a b c d r : ℕ} (hc : a + r = c) (hb : d + r = b) :
    rungE hc hb =
      (comp (tensor (id [(a, true)]) (split (a := r) (b := d) ((Nat.add_comm r d).trans hb)))
        (tensor (merge hc) (id [(d, true)])) :
          WebExpr ℕ [(a, true), (b, true)] [(c, true), (d, true)]) := (rfl)

/-- The divided-power rung `F^(r) 1_(a,b) : a↑ b↑ → c↑ d↑` with `a = c + r` and `d = b + r`: split
the left strand into `c` and `r`, then merge `r` with `b`. It moves `r` from the left strand to
the right one. -/
def rungF {a b c d r : ℕ} (ha : c + r = a) (hd : b + r = d) :
    WebExpr ℕ [(a, true), (b, true)] [(c, true), (d, true)] :=
  comp (tensor (split ha) (id [(b, true)]))
    (tensor (id [(c, true)]) (merge (a := r) (b := b) ((Nat.add_comm r b).trans hd)))

theorem rungF_def {a b c d r : ℕ} (ha : c + r = a) (hd : b + r = d) :
    rungF ha hd =
      (comp (tensor (split ha) (id [(b, true)]))
        (tensor (id [(c, true)]) (merge (a := r) (b := b) ((Nat.add_comm r b).trans hd))) :
          WebExpr ℕ [(a, true), (b, true)] [(c, true), (d, true)]) := (rfl)

/-- A `k↑` strand with an `l`-labelled side loop of opposite orientation on its right: a cup
`l↑ l↓` to the right of the strand, the merge of `k↑` and `l↑` into `(k + l)↑`, the split back,
and the cap `l↑ l↓`. -/
def sideLoop (k l : ℕ) : WebExpr ℕ [(k, true)] [(k, true)] :=
  comp (tensor (id [(k, true)]) (cup l true) :)
    (comp (tensor (merge (rfl : k + l = k + l)) (id [(l, false)]) :)
      (comp (tensor (split (rfl : k + l = k + l)) (id [(l, false)]) :)
        (tensor (id [(k, true)]) (cap l true) :)))

theorem sideLoop_def (k l : ℕ) :
    sideLoop k l =
      comp (tensor (id [(k, true)]) (cup l true) :)
        (comp (tensor (merge (rfl : k + l = k + l)) (id [(l, false)]) :)
          (comp (tensor (split (rfl : k + l = k + l)) (id [(l, false)]) :)
            (tensor (id [(k, true)]) (cap l true) :))) := (rfl)

/-- The lower half of `OWeb.mixedSquare`, a web `1↑ 1↓ → 2↑ 2↓`: a horizontal `1`-labelled edge
runs from the downward strand to the upward one, merging into `2↑` on the left and splitting off
the downward `2↓` strand on the right. The right vertex is the rotation of a split by a half turn.
-/
def mixedSquareLower : WebExpr ℕ [(1, true), (1, false)] [(2, true), (2, false)] :=
  comp (tensor (tensor (id [(1, true)]) (cup 1 true)) (id [(1, false)]) :)
    (tensor (merge (rfl : 1 + 1 = 2)) (split (rfl : 1 + 1 = 2)).rotate :)

theorem mixedSquareLower_def :
    mixedSquareLower =
      comp (tensor (tensor (id [(1, true)]) (cup 1 true)) (id [(1, false)]) :)
        (tensor (merge (rfl : 1 + 1 = 2)) (split (rfl : 1 + 1 = 2)).rotate :) := (rfl)

/-- The upper half of `OWeb.mixedSquare`, a web `2↑ 2↓ → 1↑ 1↓`: a horizontal `1`-labelled edge
runs from the upward strand to the downward one, splitting off `2↑` on the left and merging into
`2↓` on the right. The right vertex is the rotation of a merge by a half turn. -/
def mixedSquareUpper : WebExpr ℕ [(2, true), (2, false)] [(1, true), (1, false)] :=
  comp (tensor (split (rfl : 1 + 1 = 2)) (merge (rfl : 1 + 1 = 2)).rotate :)
    (tensor (tensor (id [(1, true)]) (cap 1 true)) (id [(1, false)]) :)

theorem mixedSquareUpper_def :
    mixedSquareUpper =
      comp (tensor (split (rfl : 1 + 1 = 2)) (merge (rfl : 1 + 1 = 2)).rotate :)
        (tensor (tensor (id [(1, true)]) (cap 1 true)) (id [(1, false)]) :) := (rfl)

/-- The square `R` on `1↑ 1↓` whose vertical middle edges are `2↑` on the left and `2↓` on the
right, joined to the `1↑` and `1↓` strands by two `1`-labelled horizontal edges. -/
def mixedSquare : WebExpr ℕ [(1, true), (1, false)] [(1, true), (1, false)] :=
  comp mixedSquareLower mixedSquareUpper

theorem mixedSquare_def : mixedSquare = comp mixedSquareLower mixedSquareUpper := (rfl)

/-- The web `φ_k : k↓ → j↑ N↓` for `k + j = N`: apply the cup `N↑ N↓` on the right, split `N↑`
into `k↑ j↑`, then cap `k↓ k↑`. -/
def dualExchange {k j N : ℕ} (h : k + j = N) : WebExpr ℕ [(k, false)] [(j, true), (N, false)] :=
  comp (tensor (id [(k, false)]) (cup N true) :)
    (comp (tensor (tensor (id [(k, false)]) (split h)) (id [(N, false)]) :)
      (tensor (cap k false) (id [(j, true), (N, false)]) :))

theorem dualExchange_def {k j N : ℕ} (h : k + j = N) :
    dualExchange h =
      comp (tensor (id [(k, false)]) (cup N true) :)
        (comp (tensor (tensor (id [(k, false)]) (split h)) (id [(N, false)]) :)
          (tensor (cap k false) (id [(j, true), (N, false)]) :)) := (rfl)

/-- The web `ψ_k : j↑ N↓ → k↓` for `k + j = N`: apply the cup `k↓ k↑` on the left, merge `k↑ j↑`
into `N↑`, then cap `N↑ N↓`. -/
def dualExchangeInv {k j N : ℕ} (h : k + j = N) :
    WebExpr ℕ [(j, true), (N, false)] [(k, false)] :=
  comp (tensor (cup k false) (id [(j, true), (N, false)]) :)
    (comp (tensor (tensor (id [(k, false)]) (merge h)) (id [(N, false)]) :)
      (tensor (id [(k, false)]) (cap N true) :))

theorem dualExchangeInv_def {k j N : ℕ} (h : k + j = N) :
    dualExchangeInv h =
      comp (tensor (cup k false) (id [(j, true), (N, false)]) :)
        (comp (tensor (tensor (id [(k, false)]) (merge h)) (id [(N, false)]) :)
          (tensor (id [(k, false)]) (cap N true) :)) := (rfl)

/-! ### The relations -/

open Finsupp

/-- The defining relations of the oriented `gl(N)` web category, as formal `ℤ[q, q⁻¹]`-linear
combinations of raw webs that are set equal to zero. The pivotal rotation, associativity, digon,
oriented digon, rung squash and square switch families allow arbitrary natural labels, including
`0`; the mixed square, determinant and dual exchange families keep the label ranges stated in
their constructors. `0`-labelled edges are erased when a relation is imposed. -/
inductive IsRelation (N : ℕ) :
    {s t : WebBoundary ℕ} → (WebExpr ℕ s t →₀ ℤ[T;T⁻¹]) → Prop
  /-- A strand with a label above `N` is zero. -/
  | strand (c : ℕ) (b : Bool) (hc : N < c) : IsRelation N (single (WebExpr.id [(c, b)]) 1)
  /-- **Pivotal rotation.** The full turn of a merge is the merge. -/
  | fullTurn_merge {a b c : ℕ} (h : a + b = c) :
      IsRelation N (single (merge h).fullTurn 1 - single (merge h) 1)
  /-- **Pivotal rotation.** The full turn of a split is the split. -/
  | fullTurn_split {a b c : ℕ} (h : a + b = c) :
      IsRelation N (single (split h).fullTurn 1 - single (split h) 1)
  /-- **Associativity** of merges, `(m_(k,l) ⊗ id_m) ≫ m_(k+l,m) = (id_k ⊗ m_(l,m)) ≫ m_(k,l+m)`.
  -/
  | assoc_merge (k l m : ℕ) :
      IsRelation N
        (single (comp (tensor (merge (rfl : k + l = k + l)) (WebExpr.id [(m, true)]) :)
            (merge (rfl : k + l + m = k + l + m)) :
              WebExpr ℕ [(k, true), (l, true), (m, true)] [(k + l + m, true)]) 1 -
          single (comp (tensor (WebExpr.id [(k, true)]) (merge (rfl : l + m = l + m)) :)
            (merge (Nat.add_assoc k l m).symm) :
              WebExpr ℕ [(k, true), (l, true), (m, true)] [(k + l + m, true)]) 1)
  /-- **Associativity** of splits, `s_(k+l,m) ≫ (s_(k,l) ⊗ id_m) = s_(k,l+m) ≫ (id_k ⊗ s_(l,m))`.
  -/
  | assoc_split (k l m : ℕ) :
      IsRelation N
        (single (comp (split (rfl : k + l + m = k + l + m))
            (tensor (split (rfl : k + l = k + l)) (WebExpr.id [(m, true)]) :) :
              WebExpr ℕ [(k + l + m, true)] [(k, true), (l, true), (m, true)]) 1 -
          single (comp (split (Nat.add_assoc k l m).symm)
            (tensor (WebExpr.id [(k, true)]) (split (rfl : l + m = l + m)) :) :
              WebExpr ℕ [(k + l + m, true)] [(k, true), (l, true), (m, true)]) 1)
  /-- **Digon**, `s_(k,l) ≫ m_(k,l) = [k + l choose l] id_(k+l)` (CKM (2.4)). -/
  | digon (k l : ℕ) :
      IsRelation N (single (comp (split (rfl : k + l = k + l)) (merge rfl)) 1 -
        single (WebExpr.id [(k + l, true)]) (laurentQuantumBinomial (k + l) l))
  /-- **Oriented digon**: a `k↑` strand with an `l`-labelled side loop of opposite orientation is
  `[N - k choose l]` times the strand (CKM (2.5)). For `k = 0` this is the value of a circle. -/
  | sideLoop (k l : ℕ) :
      IsRelation N (single (sideLoop k l) 1 -
        single (WebExpr.id [(k, true)]) (signedLaurentQuantumBinomial ((N : ℤ) - k) l))
  /-- **Rung squash** for `E`, `E^(r) E^(s) 1_(k,l) = [r + s choose r] E^(r+s) 1_(k,l)`
  (CKM (2.9)). -/
  | rungE_rungE {k l k' l' : ℕ} (r s : ℕ) (hk : k + (r + s) = k') (hl : l' + (r + s) = l) :
      IsRelation N
        (single (comp (rungE (c := k + s) (d := l' + r) (r := s) rfl (by omega))
            (rungE (r := r) (by omega) rfl)) 1 -
          single (rungE hk hl) (laurentQuantumBinomial (r + s) r))
  /-- **Rung squash** for `F`, `F^(r) F^(s) 1_(k,l) = [r + s choose r] F^(r+s) 1_(k,l)`
  (CKM (2.9)). -/
  | rungF_rungF {k l k' l' : ℕ} (r s : ℕ) (hk : k' + (r + s) = k) (hl : l + (r + s) = l') :
      IsRelation N
        (single (comp (rungF (c := k' + r) (d := l + s) (r := s) (by omega) rfl)
            (rungF (r := r) rfl (by omega))) 1 -
          single (rungF hk hl) (laurentQuantumBinomial (r + s) r))
  /-- **Square switch** (CKM (2.10)): on `k↑ l↑`,
  `E^(r) F^(s) 1_(k,l) = ∑_t [k - l + r - s choose t] F^(s-t) E^(r-t) 1_(k,l)`, where `F^(s)` comes
  first on the left-hand side, and a term whose labels would leave the natural numbers is zero.
  -/
  | squareSwitch {k l k' l' : ℕ} (r s : ℕ) (hk : k + r = k' + s) (hl : l' + r = l + s) :
      IsRelation N
        ((if h : s ≤ k then
            single (comp (rungF (c := k - s) (d := l + s) (r := s) (by omega) rfl)
              (rungE (c := k') (d := l') (r := r) (by omega) (by omega))) 1
          else 0) -
          ∑ t ∈ Finset.range (min r s + 1),
            if h : t ≤ r ∧ t ≤ s ∧ r - t ≤ l then
              single (comp (rungE (c := k + (r - t)) (d := l - (r - t)) (r := r - t) rfl
                  (by omega))
                (rungF (c := k') (d := l') (r := s - t) (by omega) (by omega)))
                (signedLaurentQuantumBinomial ((k : ℤ) - l + r - s) t)
            else 0)
  /-- **Mixed squares**: for `N ≥ 2`, on `1↑ 1↓`,
  `cap ≫ cup - R = [2 - N] id`, where `R` is `OWeb.mixedSquare` (Queffelec–Sartori (6.15c)). -/
  | mixedSquare (hN : 2 ≤ N) :
      IsRelation N (single (comp (cap 1 true) (cup 1 true) :
          WebExpr ℕ [(1, true), (1, false)] [(1, true), (1, false)]) 1 - single mixedSquare 1 -
        single (WebExpr.id [(1, true), (1, false)]) (laurentQuantumInteger (2 - N)))
  /-- **Determinant invertibility**: the cap `N↑ N↓ → ∅` followed by the cup `∅ → N↑ N↓` is the
  identity of `N↑ N↓`. -/
  | determinant :
      IsRelation N (single (comp (cap N true) (cup N true) :
          WebExpr ℕ [(N, true), (N, false)] [(N, true), (N, false)]) 1 -
        single (WebExpr.id [(N, true), (N, false)]) 1)
  /-- **Dual exchange**, `φ_k ≫ ψ_k = id_(k↓)` for `1 ≤ k ≤ N - 1`. -/
  | dualExchange_comp {k j : ℕ} (hk : 0 < k) (hj : 0 < j) (h : k + j = N) :
      IsRelation N (single (comp (dualExchange h) (dualExchangeInv h)) 1 -
        single (WebExpr.id [(k, false)]) 1)
  /-- **Dual exchange**, `ψ_k ≫ φ_k = id_((N-k)↑ N↓)` for `1 ≤ k ≤ N - 1`. -/
  | dualExchangeInv_comp {k j : ℕ} (hk : 0 < k) (hj : 0 < j) (h : k + j = N) :
      IsRelation N (single (comp (dualExchangeInv h) (dualExchange h)) 1 -
        single (WebExpr.id [(j, true), (N, false)]) 1)
  /-- The mirror image of a relation is a relation. -/
  | mirror {s t : WebBoundary ℕ} {c : WebExpr ℕ s t →₀ ℤ[T;T⁻¹]} :
      IsRelation N c → IsRelation N (c.mapDomain WebExpr.mirror)

end OWeb

end TauCeti
